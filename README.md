# Exponentially Sharper Rational LP Gaps, Effective Payoff-Rank Support Compression, and Sharp $b$-ary Matching-Tree PPAD-Hardness for Extensive-Form NFCE

**Author:** Lluis Eriksson
**Target Preprint:** V. Cheval, F. Horn, S. Paul, and M. Shirmohammadi, *Computing Normal-Form Correlated Equilibria in Extensive-Form Games is in PPAD* (`arXiv:2611.34897v1`, Nov 2026)
**Licenses:** MIT (code, Lean 4 proofs, certificates) / CC-BY-4.0 (manuscript, figures)

## Main Contributions

1. **Theorem 1 (Exponentially Sharper Uniform Rational LP Gap):**
   - Replaces Cheval et al.'s tree-wide denominator product $B = \prod_{r\in\mathcal{R}} \operatorname{den}(r)$ with the exact path-LCM denominator $L = \operatorname{lcm}_{z,i}\operatorname{den}(p_c(z) u_i(z)) \mid B$, achieving up to **$632\times$** bit-length savings on depth-10 binary chance trees.
   - Uses an unscaled probability-simplex row + scaled variable $\tilde{t} = L t$ + column-norm Hadamard estimation on the active support of size $r \le K$ to prove $t^*(S) > 0 \implies t^*(S) \ge (\sqrt{r}(1 + r L^2)^{r/2} L)^{-1}$, halving the dimension exponent even when $L = B$.
2. **Theorem 2 (Effective Payoff-Rank Support Compression & Two-Player Collapse):**
   - Introduces the polynomial-time computable effective payoff-deviation rank $r_i \le d_i$, tightening the PPAD-computable support bound to $K_{\mathrm{eff}} = \min(\prod_i(d_i+1), 1 + \sum_i(d_i+1)r_i) \le K$.
   - Proves the exact $2$-player collapse $2(K - \kappa_d) = d_1^2 + d_2^2 + (d_1 - d_2)^2 \ge 0$ (sharp on matching trees $M_m$).
3. **Theorem 3 (Arbitrary-$m$ Trees, Exact $b$-ary Optimality, Leaf-Count Completeness, and Structural Barriers):**
   - Removes $m = 2^k$ via arbitrary-$m$ balanced binary matching trees ($|V|=6m-5$, $N=3m-2$, $d_i=m-1$ for every $m \ge 2$), cutting the $\mathrm{PPAD}$-hardness tree size by **$8.4\times$–$15.9\times$** under $\kappa_d$ and **$43.8\times$–$86.5\times$** under $\kappa_+$.
   - Proves exact optimality of node slope $6$ uniquely at $b \in \{2, 3\}$ (with ternary $b=3$ halving matching info sets!) and unique leaf-count optimality $3m-2$ at $b=2$, giving $\mathrm{PPAD}$-completeness under $\kappa_{N+} = \max\{\kappa_d, \lfloor N^2/9\rfloor\}$ for all $r \ge 3$.
   - Exhibits explicit correlated ($2m^2$ support, $c=1/18$, constant Nash regret $1/12$) and chance-parallel ($2q$-player $m^2$-support) barriers.

## Verification & Reproduction

```bash
lean -DwarningAsError=true lean/NFCESharpGapAndSupport.lean
python verification/verify_nfce_sharp_gap.py
pytest -q tests/test_adversarial.py
python scripts/generate_figures.py
```

## AI Disclosure
Google Antigravity assisted with symbolic determinant bounds, exact rational Carathéodory/BFS verification, Lean 4 formalization, and manuscript drafting. All mathematical proofs, certificates, and claims were audited and verified by Lluis Eriksson.
