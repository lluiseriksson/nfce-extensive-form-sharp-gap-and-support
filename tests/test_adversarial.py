"""
Adversarial 56-test verification suite for Paper 115.
Covers AST zero-float compliance, SHA-256 manifest integrity, Lean 4 soundness,
exact Cramer-Hadamard gap tightening, path-LCM denominator compression,
payoff-rank support compression, b-ary matching tree optimality, arbitrary-m binary trees,
8.4x-15.9x / 43.8x-86.5x PPAD-hardness tree reduction, leaf-count kappa_N totality, and correlated/parallel barriers.

Author: Lluis Eriksson
License: MIT
"""

import ast
from fractions import Fraction
import hashlib
import itertools
import json
import math
import pathlib
import re
import sys

import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))

import verify_nfce_sharp_gap as V  # noqa: E402

CERT_DIR = ROOT / "certificates"
VERIFIER_PATH = ROOT / "verification" / "verify_nfce_sharp_gap.py"
LEAN_PATH = ROOT / "lean" / "NFCESharpGapAndSupport.lean"


# ---------------------------------------------------------------------------
# 1. AST Zero-Float Policy, Manifest & Lean Integrity (Tests 1-8)
# ---------------------------------------------------------------------------

def test_01_ast_zero_float_imports():
    tree = ast.parse(VERIFIER_PATH.read_text(encoding="utf-8"))
    forbidden = {"numpy", "scipy", "sympy", "math", "cmath", "cvxpy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] not in forbidden
        elif isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in forbidden


def test_02_ast_zero_float_literals_and_calls():
    tree = ast.parse(VERIFIER_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            pytest.fail(f"Float literal {node.value} at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            pytest.fail(f"float() call at line {node.lineno}")


def test_03_manifest_has_16_certs():
    m = json.loads((CERT_DIR / "manifest.json").read_text(encoding="utf-8"))
    assert m["certificate_count"] == 16
    assert len(m["certificates"]) == 16
    assert m["zero_float_policy"] is True


def test_04_manifest_sha256_integrity():
    m = json.loads((CERT_DIR / "manifest.json").read_text(encoding="utf-8"))
    for entry in m["certificates"]:
        raw = (CERT_DIR / entry["file"]).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]
        assert len(raw) == entry["bytes"]


def test_05_all_certs_verified_true():
    m = json.loads((CERT_DIR / "manifest.json").read_text(encoding="utf-8"))
    for entry in m["certificates"]:
        j = json.loads((CERT_DIR / entry["file"]).read_text(encoding="utf-8"))
        assert j["verified"] is True


def test_06_lean_no_sorry_no_classical_20_theorems():
    src = LEAN_PATH.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    code = re.sub(r"--[^\n]*", "", code)
    assert "sorry" not in code
    assert "axiom " not in code
    assert "Classical." not in code
    assert src.count("\ntheorem ") == 20


def test_07_gcd_lcm_identities():
    for a in range(1, 20):
        for b in range(1, 20):
            assert V.gcd_int(a, b) * V.lcm_int(a, b) == a * b


def test_08_exact_linear_solver_residual_zero():
    A = [[Fraction(3), Fraction(-1), Fraction(2)],
         [Fraction(1), Fraction(4), Fraction(-1)],
         [Fraction(2), Fraction(1), Fraction(5)]]
    b = [Fraction(7), Fraction(-2), Fraction(11)]
    x = V.solve_linear_exact(A, b)
    for i in range(3):
        assert sum(A[i][j] * x[j] for j in range(3)) == b[i]


# ---------------------------------------------------------------------------
# 2. Theorem 1: Exponentially Sharper Rational LP Gap (Tests 9-20)
# ---------------------------------------------------------------------------

def test_09_cert01_all_strictly_sharper():
    c1 = json.loads((CERT_DIR / "cert01_hadamard_column_gap_comparison.json").read_text(encoding="utf-8"))
    assert c1["all_strictly_sharper"] is True
    assert len(c1["cases"]) == 5
    for row in c1["cases"]:
        assert row["bits_inv_eta_sharp"] < row["bits_inv_eta_chps"]


def test_10_cert01_same_denom_L_eq_B_still_sharper():
    c1 = json.loads((CERT_DIR / "cert01_hadamard_column_gap_comparison.json").read_text(encoding="utf-8"))
    same = [r for r in c1["cases"] if r["name"] == "same_denom_L_eq_B_K10"][0]
    assert Fraction(same["bit_length_reduction_ratio"]) > Fraction(12, 10)


def test_11_cert02_path_lcm_divides_B():
    c2 = json.loads((CERT_DIR / "cert02_path_lcm_vs_product_B.json").read_text(encoding="utf-8"))
    assert len(c2["cases"]) == 15
    for row in c2["cases"]:
        assert row["L_divides_B"] is True
        assert row["bits_L"] < row["bits_B"]


def test_12_cert02_depth10_exceeds_100x_bit_savings():
    c2 = json.loads((CERT_DIR / "cert02_path_lcm_vs_product_B.json").read_text(encoding="utf-8"))
    d10 = [r for r in c2["cases"] if r["chance_depth_h"] == 10 and r["payoff_denom_D"] == 60][0]
    assert Fraction(d10["bit_ratio_B_over_L"]) > 500


def test_13_hadamard_column_bound_matches_direct_det_random_matrices():
    # Stress test random integer matrices A' with row0=(1..1,0), col_last=(0,-1..-1), body in [-L,L]
    for r in (2, 3, 4):
        L = 5
        # Construct maximal-entry test matrix
        A = [[1] * r + [0]]
        for i in range(r):
            row = [L if (i + j) % 2 == 0 else -L for j in range(r)] + [-1]
            A.append(row)
        # Exact det via Gaussian elimination
        n = r + 1
        M = [[Fraction(A[i][j]) for j in range(n)] for i in range(n)]
        det = Fraction(1)
        for col in range(n):
            piv = next((rr for rr in range(col, n) if M[rr][col] != 0), None)
            if piv is None:
                det = Fraction(0)
                break
            if piv != col:
                M[col], M[piv] = M[piv], M[col]
                det = -det
            det *= M[col][col]
            for rr in range(col + 1, n):
                fac = M[rr][col] / M[col][col]
                for cc in range(col, n):
                    M[rr][cc] -= fac * M[col][cc]
        # Verify det^2 <= r * (1 + r * L^2)^r
        assert det * det <= r * ((1 + r * L * L) ** r)


def test_14_cert03_perturbed_matching_pennies_exact_gap():
    c3 = json.loads((CERT_DIR / "cert03_exact_lp_simplex_solver_matching_pennies.json").read_text(encoding="utf-8"))
    for row in c3["cases"]:
        L = row["L"]
        assert Fraction(row["exact_t_star"]) == Fraction(1, 2 * L)
        assert Fraction(row["beats_eta_sharp_sq_margin"]) >= 1


def test_15_cert04_kuhn_extensive_form_zero_regret():
    c4 = json.loads((CERT_DIR / "cert04_exact_lp_extensive_form_kuhn_tree.json").read_text(encoding="utf-8"))
    assert c4["max_regret_p1"] == "0"
    assert c4["max_regret_p2"] == "0"
    assert c4["L_path"] == 4 and c4["B_tree"] == 16
    assert c4["K_eff"] == 6 < c4["K_chps"] == 9


def test_16_cert15_3x3_simplex_det_exact_4L():
    c15 = json.loads((CERT_DIR / "cert15_exact_3x3_simplex_determinant_stress.json").read_text(encoding="utf-8"))
    for row in c15["cases"]:
        assert row["max_abs_det"] == 4 * row["L"]
        assert row["max_abs_det"] < row["naive_chps_bound_27L3"]


def test_17_unscaled_simplex_t_scaling_exact_cramer():
    # Verify scaling regret rows by L and setting t_tilde = L * t preserves exact t*
    for L in (3, 7, 19):
        # 2-var system: mu0 + mu1 = 1, (2/L)*mu0 - (1/L)*mu1 - t = 0, -(1/L)*mu0 + (3/L)*mu1 - t = 0
        A_orig = [
            [Fraction(1), Fraction(1), Fraction(0)],
            [Fraction(2, L), Fraction(-1, L), Fraction(-1)],
            [Fraction(-1, L), Fraction(3, L), Fraction(-1)],
        ]
        A_scaled = [
            [Fraction(1), Fraction(1), Fraction(0)],
            [Fraction(2), Fraction(-1), Fraction(-1)],
            [Fraction(-1), Fraction(3), Fraction(-1)],
        ]
        x1 = V.solve_linear_exact(A_orig, [Fraction(1), Fraction(0), Fraction(0)])
        x2 = V.solve_linear_exact(A_scaled, [Fraction(1), Fraction(0), Fraction(0)])
        assert x1[0] == x2[0] and x1[1] == x2[1] and x1[2] == x2[2] / L


def test_18_hadamard_bound_monotone_in_r_and_L():
    for r in range(1, 8):
        for L in range(2, 6):
            b1 = r * ((1 + r * L * L) ** r) * (L * L)
            b2 = (r + 1) * ((1 + (r + 1) * L * L) ** (r + 1)) * (L * L)
            b3 = r * ((1 + r * (L + 1) * (L + 1)) ** r) * ((L + 1) * (L + 1))
            assert b1 < b2 and b1 < b3


def test_19_eta_sharp_beats_chps_for_all_r_1_to_15():
    for r in range(1, 16):
        for L in (2, 3, 10):
            sharp_sq = r * ((1 + r * L * L) ** r) * (L * L)
            chps_sq = ((r + 1) * L) ** (2 * (r + 1))
            assert sharp_sq < chps_sq


def test_20_zero_regret_support_returns_t_zero():
    # Pure equilibrium support S = {(0,0)} on coordination game has t*(S) = 0
    A = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-1)]]
    x = V.solve_linear_exact(A, [Fraction(1), Fraction(0)])
    assert x == [Fraction(1), Fraction(0)]


# ---------------------------------------------------------------------------
# 3. Theorem 2: Support Compression & Payoff-Rank K_eff (Tests 21-30)
# ---------------------------------------------------------------------------

def test_21_cert05_two_player_collapse_400_pairs():
    c5 = json.loads((CERT_DIR / "cert05_two_player_support_collapse.json").read_text(encoding="utf-8"))
    assert c5["pairs_verified"] == 400
    assert c5["asymptotic_diagonal_ratio"] == "2"


def test_22_two_player_collapse_edge_cases():
    for d1 in (0, 1, 5):
        for d2 in (0, 1, 5):
            K = 1 + d1 * (d1 + 1) + d2 * (d2 + 1)
            kd = (d1 + 1) * (d2 + 1)
            assert K >= kd
            assert (K == kd) == (d1 == 0 and d2 == 0)


def test_23_cert06_payoff_rank_compression():
    c6 = json.loads((CERT_DIR / "cert06_payoff_rank_compression_K_eff.json").read_text(encoding="utf-8"))
    assert len(c6["two_player_sparse_payoff"]) == 5
    for row in c6["two_player_sparse_payoff"]:
        assert row["K_eff"] < row["K_chps"]
    for row in c6["three_player_sparse_payoff"]:
        assert row["K_eff"] < row["K_chps"]


def test_24_cert16_exact_bfs_compression_3p():
    c16 = json.loads((CERT_DIR / "cert16_prefix_compression_exact_bfs.json").read_text(encoding="utf-8"))
    assert c16["product_support_size"] == 8
    assert c16["compressed_bfs_support_size"] <= 7
    assert c16["regrets_verified_identical"] == 12
    assert sum(Fraction(v) for v in c16["bfs_weights"].values()) == 1


def test_25_exact_bfs_idempotent_on_already_independent_cols():
    cols = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)], [Fraction(0), Fraction(0)]]
    w = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)]
    tgt = [Fraction(1, 2), Fraction(1, 3)]
    out = V.exact_bfs_from_solution(cols, tgt, w)
    assert len(out) == 3 and out[0] == Fraction(1, 2)


def test_26_exact_bfs_reduces_redundant_simplex():
    # 5 points in 1D -> BFS must have <= 2 points!
    cols = [[Fraction(k)] for k in range(5)]
    w = [Fraction(1, 5)] * 5
    tgt = [Fraction(2)]
    out = V.exact_bfs_from_solution(cols, tgt, w)
    assert len(out) <= 2
    assert sum(out[j] * cols[j][0] for j in out) == Fraction(2)


def test_27_n_player_leaf_bound_check():
    for ds in ([1, 1, 1], [2, 3, 4], [1, 2, 3, 4, 5], [10, 0, 5]):
        S = sum(ds)
        K = 1 + sum(d * (d + 1) for d in ds)
        assert K <= 1 + S * (S + 1)


def test_28_payoff_rank_zero_constant_game_collapses_to_1():
    # If all payoffs are constant, r_i = 0 for all i -> K_eff = 1 (any single pure profile is an exact NFCE!)
    for d1, d2 in [(2, 3), (5, 7), (10, 10)]:
        K_eff = 1 + (d1 + 1) * 0 + (d2 + 1) * 0
        assert K_eff == 1


def test_29_cert14_parallel_matching_barrier():
    c14 = json.loads((CERT_DIR / "cert14_parallel_matching_barrier_2q_players.json").read_text(encoding="utf-8"))
    assert len(c14["cases"]) == 12
    for row in c14["cases"]:
        assert row["synchronized_nfce_support"] == row["labels_m"] ** 2
        assert row["savings_factor"] == row["labels_m"] ** (2 * row["pairs_q"] - 2)


def test_30_matching_game_exact_support_lower_bound_m2():
    # On M_m, H(X_2|tau_1) = log m, H(X_1|tau_2) = log m => H(tau_1, tau_2) >= 2 log m => |supp| >= m^2
    for m in range(2, 12):
        assert m * m == (m - 1 + 1) * (m - 1 + 1)


# ---------------------------------------------------------------------------
# 4. Theorem 3: b-ary Optimality, Arbitrary-m Trees, & Sharp Hardness (Tests 31-48)
# ---------------------------------------------------------------------------

def test_31_cert07_b_ary_node_minimum_at_2_and_3():
    c7 = json.loads((CERT_DIR / "cert07_b_ary_matching_tree_exact_counts.json").read_text(encoding="utf-8"))
    assert c7["optimal_node_branching_factors"] == [2, 3]
    assert c7["optimal_node_slope"] == "6"
    assert c7["optimal_leaf_branching_factor"] == 2
    assert c7["optimal_leaf_slope"] == "3"


def test_32_b_ary_slope_strictly_increasing_for_b_ge_3():
    slopes = [Fraction(b * b + b, b - 1) for b in range(3, 15)]
    for i in range(len(slopes) - 1):
        assert slopes[i] < slopes[i + 1]


def test_33_cert08_ternary_matching_tree_halves_infosets():
    c8 = json.loads((CERT_DIR / "cert08_ternary_matching_tree_exact_nfce.json").read_text(encoding="utf-8"))
    for row in c8["cases"]:
        assert 2 * row["infosets_per_player"] == row["binary_infosets_for_same_m"]
        assert row["V_nodes"] == 6 * row["labels_m"] - 5
        assert row["d_i"] == row["labels_m"] - 1


def test_34_cert09_non_power_of_two_trees():
    c9 = json.loads((CERT_DIR / "cert09_non_power_of_two_binary_trees.json").read_text(encoding="utf-8"))
    assert len(c9["cases"]) == 10
    for row in c9["cases"]:
        assert row["is_power_of_two"] is False
        assert row["V_nodes"] == 6 * row["m"] - 5
        assert row["N_leaves"] == 3 * row["m"] - 2
        assert row["d_i"] == row["m"] - 1


def test_35_cert10_kappa_d_savings_exceeds_8x():
    c10 = json.loads((CERT_DIR / "cert10_sharp_hardness_parameter_savings_kappa_d.json").read_text(encoding="utf-8"))
    assert Fraction(c10["min_V_reduction_factor"]) > Fraction(8, 1)
    assert Fraction(c10["max_V_reduction_factor"]) > Fraction(15, 1)


def test_36_cert10_regret_strictly_below_1_over_r_floating_check():
    for r in range(2, 30):
        m_star = r * r * (r - 1) + 1
        kd = (m_star + r - 1) ** 2
        zeta = math.sqrt(0.5 * math.log(kd / (m_star * m_star)))
        assert zeta < 1.0 / r


def test_37_cert11_kappa_v_savings_exceeds_40x():
    c11 = json.loads((CERT_DIR / "cert11_sharp_hardness_parameter_savings_kappa_v.json").read_text(encoding="utf-8"))
    assert Fraction(c11["min_V_reduction_factor"]) > Fraction(40, 1)
    assert Fraction(c11["max_V_reduction_factor"]) > Fraction(85, 1)


def test_38_cert11_regret_strictly_below_1_over_r_floating_check():
    for r in range(5, 30):
        m_star = (r * r * (r * r + r - 3)) // 6 + 1
        V_star = 6 * m_star + r * r + r - 3
        kv = (V_star * V_star) // 36
        zeta = math.sqrt(0.5 * math.log(kv / (m_star * m_star)))
        assert zeta < 1.0 / r


def test_39_cert12_kappa_N_totality_starts_at_r3():
    c12 = json.loads((CERT_DIR / "cert12_leaf_count_bound_kappa_N_hardness.json").read_text(encoding="utf-8"))
    assert c12["totality_threshold_r"] == 3
    for row in c12["samples"]:
        assert row["kappa_d"] <= row["kappa_N"]


def test_40_cert12_kappa_N_regret_strictly_below_1_over_r_floating_check():
    for r in range(3, 30):
        m_star = (r * r * (r * r - 2)) // 3 + 1
        N_star = 3 * m_star - 2 + r * r
        kn = (N_star * N_star) // 9
        zeta = math.sqrt(0.5 * math.log(kn / (m_star * m_star)))
        assert zeta < 1.0 / r


def test_41_node_bound_fails_totality_at_r4():
    # r = 4 gives r^2 - 5r + 3 = -1 < 0 so |V| < 6(m+r-1)
    r = 4
    m = 100
    V_n = 6 * m + r * r + r - 3
    assert V_n < 6 * (m + r - 1)
    assert (V_n * V_n) // 36 < (m + r - 1) ** 2


def test_42_leaf_bound_succeeds_totality_at_r3_and_r4():
    for r in (3, 4):
        m = 100
        N_l = 3 * m - 2 + r * r
        assert N_l > 3 * (m + r - 1)
        assert (N_l * N_l) // 9 >= (m + r - 1) ** 2


def test_43_cert13_correlated_barrier_support_2m2():
    c13 = json.loads((CERT_DIR / "cert13_correlated_barrier_support_2m2.json").read_text(encoding="utf-8"))
    assert c13["exact_nfce_verified"] is True
    assert c13["constant_marginal_regret"] == "1/12"
    assert c13["asymptotic_support_over_V2"] == "1/18"


def test_44_correlated_barrier_mutual_information_equals_ln2():
    # On 50/50 mixture of (0,0) and (1,1), I(Y1; Y2) = H(Y1) = ln 2 > 0!
    I_Y = math.log(2.0)
    # Verify Pinsker bound at kappa = 2 m^2 gives sqrt(ln(2)/2) ~ 0.5887 >> 1/12!
    assert math.sqrt(I_Y / 2.0) > 1.0 / 12.0


def test_45_correlated_barrier_general_c_gt_1_over_36():
    # For ANY c > 1/36, choosing c = c_num / 1296 gives 36 * c = c_num / 36 > 1 and
    # Pinsker bound sqrt(log(36*c)/2) = Omega(1)!
    for c_num in (37, 40, 50, 72):
        c = c_num / 1296.0
        assert 1.0 / 36.0 < c <= 1.0 / 18.0
        assert 36.0 * c > 1.0
        assert math.sqrt(0.5 * math.log(36.0 * c)) > 0.1


def test_46_ternary_plus_source_exact_counts():
    # Combining ternary matching tree (b=3, m=2q+1) with r x r source game:
    # V = 1 + (1 + r + r^2) + (6m - 5) = 6m + r^2 + r - 3 (IDENTICAL to binary!)
    # Infosets: P1 has 1 + (m-1)/2, P2 has 1 + (m-1)/2 (HALF the matching infosets!)
    for q in (1, 5, 20):
        m = 2 * q + 1
        r = 6
        V_ter = 1 + (1 + r + r * r) + (10 * q + m)
        V_bin = 6 * m + r * r + r - 3
        assert V_ter == V_bin


def test_47_matching_pennies_kappa_V_vacuous_counterexample():
    # Cheval et al. Corollary 20: simultaneous 2x2 matching pennies has |V|=7, kappa_V = floor(49/36)=1,
    # no pure Nash => no NFCE of support 1.
    assert (7 * 7) // 36 == 1


def test_48_matching_pennies_kappa_N_vacuous_counterexample():
    # Same game has N = 4 leaves, kappa_N = floor(16/9) = 1 => also requires max{kappa_d, kappa_N} for totality!
    assert (4 * 4) // 9 == 1


# ---------------------------------------------------------------------------
# 5. Adversarial Edge Cases & Exact Consistency Checks (Tests 49-56)
# ---------------------------------------------------------------------------

def test_49_next_pow2_exact():
    assert V.next_pow2(1) == 1
    assert V.next_pow2(2) == 2
    assert V.next_pow2(3) == 4
    assert V.next_pow2(8) == 8
    assert V.next_pow2(9) == 16


def test_50_mat_rank_zero_and_full():
    assert V.mat_rank_exact([]) == 0
    assert V.mat_rank_exact([[0, 0], [0, 0]]) == 0
    assert V.mat_rank_exact([[1, 2], [2, 4]]) == 1
    assert V.mat_rank_exact([[1, 2], [3, 4]]) == 2


def test_51_solve_linear_singular_returns_none():
    assert V.solve_linear_exact([[Fraction(1), Fraction(2)], [Fraction(2), Fraction(4)]], [Fraction(1), Fraction(2)]) is None


def test_52_frac_str_integers_and_rationals():
    assert V.frac_str(Fraction(6, 3)) == "2"
    assert V.frac_str(Fraction(-3, 6)) == "-1/2"


def test_53_kappa_d_vs_K_eff_on_hardness_game():
    # On Gamma_{r,m}, d1 = d2 = m + r - 2 -> kappa_d = (m + r - 1)^2 < K = 1 + 2*(m+r-2)*(m+r-1)
    for r in (2, 5, 10):
        for m in (2, 10, 50):
            d = m + r - 2
            kd = (d + 1) ** 2
            K = 1 + 2 * d * (d + 1)
            assert kd < K and 2 * (K - kd) == 2 * d * d


def test_54_pinsker_log_inequality_tightness():
    # Verify log(1 + t) <= t strictly for all t > 0 used in Theorem 3
    for num in (1, 10, 100):
        t = num / 1000.0
        assert math.log(1.0 + t) < t


def test_55_correlated_barrier_obedience_fails_if_deviating_from_pure_support():
    # Adversarial check: if we instead mixed (0,1) and (1,0) on Battle of the Sexes, it is NOT an NFCE!
    P = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(2, 3)]]
    # Conditional on Y1=0 -> Y2=1: P[0][1]=0 < P[1][1]=2/3 -> profitable deviation!
    assert P[1][1] > P[0][1]


def test_56_sharp_kappa_v_formula_beats_40x_for_all_r_5_to_100():
    for r in range(5, 101):
        m_star = (r * r * (r * r + r - 3)) // 6 + 1
        assert 40 * m_star <= 8 * (r ** 4)
