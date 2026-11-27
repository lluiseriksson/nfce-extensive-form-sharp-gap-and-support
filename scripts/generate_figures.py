"""
Publication-grade 300-DPI figure generator for Paper 115.
Generates:
  1. figures/fig1_lp_gap_and_support_compression.png
     (Left: Exponential bit-length reduction log_2(1/eta) of our Path-LCM + Hadamard-Column
      bound vs Cheval et al.'s product-B bound across chance depths h = 2..10.
      Right: Effective payoff-rank support compression K_eff vs K_CHPS and 2-player kappa_d collapse.)
  2. figures/fig2_bary_optimality_and_hardness_savings.png
     (Left: Exact b-ary matching tree node slope (b^2+b)/(b-1) showing sharp minimum 6 at b in {2,3}
      and leaf slope (b+1) showing unique minimum 3 at b=2, plus halving of info sets at b=3.
      Right: Reduction size |V| savings factor (8.4x-15.9x for kappa_d, 43.8x-86.5x for kappa_+) via
      arbitrary-m binary trees and sharp Pinsker thresholds.)

Author: Lluis Eriksson
License: CC-BY-4.0 / MIT
"""

from fractions import Fraction
import json
import pathlib

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.4,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.linewidth": 0.9,
})


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), dpi=300)

    # Panel (a): Bit length of B vs Path-LCM L on depth-h binary chance tree (D=10, cert02)
    c2 = json.loads((CERT_DIR / "cert02_path_lcm_vs_product_B.json").read_text(encoding="utf-8"))
    rows_d10 = [r for r in c2["cases"] if r["payoff_denom_D"] == 10]
    hs = [r["chance_depth_h"] for r in rows_d10]
    bits_B = [r["bits_B"] for r in rows_d10]
    bits_L = [r["bits_L"] for r in rows_d10]

    ax1.plot(hs, bits_B, marker="o", color="#dc3545", linewidth=2.2, label=r"Cheval et al. $\log_2 B$ (tree-wide product)")
    ax1.plot(hs, bits_L, marker="s", color="#0d6efd", linewidth=2.2, label=r"Theorem 1 $\log_2 L_{\mathrm{path}}$ (path LCM)")
    ax1.fill_between(hs, bits_L, bits_B, color="#0d6efd", alpha=0.12)
    ax1.set_yscale("log")
    ax1.set_xticks(hs)
    ax1.set_xlabel(r"Binary chance-tree depth $h$ ($N = 2^h$ leaves, $D=10$)")
    ax1.set_ylabel(r"Denominator bit length (log scale)")
    ax1.set_title(r"(a) Exponential Path-LCM Bit-Length Savings")
    ax1.annotate(
        f"$h=10$: {bits_B[-1]} bits vs. {bits_L[-1]} bits\n({bits_B[-1]/bits_L[-1]:.0f}$\\times$ smaller)",
        xy=(10, bits_B[-1]), xytext=(5.6, 120),
        arrowprops=dict(arrowstyle="->", color="#dc3545", lw=1.1),
        fontsize=8.3, color="#b02a37",
        bbox=dict(boxstyle="round,pad=0.25", facecolor="#fff5f5", edgecolor="#dc3545", alpha=0.92),
    )
    ax1.grid(True, which="both", alpha=0.24, linestyle="--")
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92)

    # Panel (b): Support bound comparison on symmetric 2-player games d1 = d2 = d (K_CHPS vs kappa_d vs K_eff(r=2))
    ds = np.arange(2, 21)
    K_chps = 1 + 2 * ds * (ds + 1)
    kd = (ds + 1) ** 2
    K_eff_r2 = np.minimum(kd, 1 + 2 * (ds + 1) * 2)

    ax2.plot(ds, K_chps, color="#dc3545", linewidth=2.2, linestyle="--", label=r"Cheval et al. $K = 1 + 2d(d+1)$")
    ax2.plot(ds, kd, color="#0d6efd", linewidth=2.2, label=r"Sharp 2-player bound $\kappa_d = (d+1)^2$ ($2\times$ smaller)")
    ax2.plot(ds, K_eff_r2, color="#198754", linewidth=2.2, label=r"Payoff-rank bound $K_{\mathrm{eff}}$ ($r_i = 2$, linear!)")
    ax2.fill_between(ds, kd, K_chps, color="#dc3545", alpha=0.10)
    ax2.fill_between(ds, K_eff_r2, kd, color="#198754", alpha=0.14)

    ax2.set_xlim(2, 20)
    ax2.set_ylim(0, 900)
    ax2.set_xlabel(r"Realization-polytope dimension $d = d_1 = d_2$")
    ax2.set_ylabel(r"Certified NFCE support bound")
    ax2.set_title(r"(b) 2-Player Collapse $\kappa_d$ and Payoff-Rank $K_{\mathrm{eff}}$")
    ax2.grid(True, alpha=0.25, linestyle="--")
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_lp_gap_and_support_compression.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), dpi=300)

    # Panel (a): Exact b-ary matching tree slopes (cert07)
    bs = np.arange(2, 11)
    node_slope = (bs * bs + bs) / (bs - 1)
    leaf_slope = bs + 1.0

    ax1.plot(bs, node_slope, marker="o", color="#0d6efd", linewidth=2.2, label=r"Node slope $|V_b|/m = (b^2+b)/(b-1)$")
    ax1.plot(bs, leaf_slope, marker="s", color="#198754", linewidth=2.2, label=r"Leaf slope $N_b/m = b+1$")
    ax1.scatter([2, 3], [6.0, 6.0], color="#dc3545", s=75, zorder=6, edgecolor="black", linewidth=0.8,
                label=r"Optimal node slope $=6$ ($b \in \{2,3\}$)")
    ax1.scatter([2], [3.0], color="#fd7e14", marker="D", s=65, zorder=6, edgecolor="black", linewidth=0.8,
                label=r"Unique optimal leaf slope $=3$ ($b=2$)")
    ax1.annotate(
        r"$b=3$: same $|V|=6m-5$," + "\nhalf the info sets!",
        xy=(3, 6.0), xytext=(4.3, 4.2),
        arrowprops=dict(arrowstyle="->", color="#dc3545", lw=1.1),
        fontsize=8.3, color="#b02a37",
        bbox=dict(boxstyle="round,pad=0.25", facecolor="#fff5f5", edgecolor="#dc3545", alpha=0.92),
    )

    ax1.set_xticks(bs)
    ax1.set_ylim(2.0, 13.5)
    ax1.set_xlabel(r"Matching-tree branching factor $b$")
    ax1.set_ylabel(r"Asymptotic tree-size slope per label $m$")
    ax1.set_title(r"(a) Exact $b$-ary Matching-Tree Optimality")
    ax1.grid(True, alpha=0.25, linestyle="--")
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92, fontsize=7.9)

    # Panel (b): Reduction tree size |V| savings factor for kappa_d and kappa_+ across r in [5, 25]
    rs_d = np.arange(5, 26)
    v_ratio_d = []
    v_ratio_v = []
    for r in rs_d:
        r_i = int(r)
        m_chps_d = 1 << (8 * r_i ** 3 - 1).bit_length()
        m_star_d = r_i * r_i * (r_i - 1) + 1
        V_cd = 6 * m_chps_d + r_i * r_i + r_i - 3
        V_sd = 6 * m_star_d + r_i * r_i + r_i - 3
        v_ratio_d.append(V_cd / V_sd)

        m_chps_v = 1 << (8 * r_i ** 4 - 1).bit_length()
        m_star_v = (r_i * r_i * (r_i * r_i + r_i - 3)) // 6 + 1
        V_cv = 6 * m_chps_v + r_i * r_i + r_i - 3
        V_sv = 6 * m_star_v + r_i * r_i + r_i - 3
        v_ratio_v.append(V_cv / V_sv)

    ax2.plot(rs_d, v_ratio_v, marker="o", color="#dc3545", linewidth=2.0,
             label="Node bound $\\kappa_+$: $43.8\\times$–$86.5\\times$ smaller $|V|$")
    ax2.plot(rs_d, v_ratio_d, marker="s", color="#0d6efd", linewidth=2.0,
             label="Dimension bound $\\kappa_d$: $8.4\\times$–$15.9\\times$ smaller $|V|$")
    ax2.axhline(48.0, color="#dc3545", linestyle=":", linewidth=1.1, alpha=0.7)
    ax2.axhline(8.0, color="#0d6efd", linestyle=":", linewidth=1.1, alpha=0.7)

    ax2.set_xlim(4.5, 25.5)
    ax2.set_ylim(0, 115)
    ax2.set_xlabel(r"Source bimatrix game size $r$")
    ax2.set_ylabel(r"Tree-size reduction factor $|V_{\mathrm{CHPS}}| / |V^*|$")
    ax2.set_title(r"(b) Reduction Size Savings via Arbitrary-$m$ Trees")
    ax2.grid(True, alpha=0.25, linestyle="--")
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92, fontsize=8.2)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_bary_optimality_and_hardness_savings.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print(f"FIGURES GENERATED IN {FIG_DIR}")
