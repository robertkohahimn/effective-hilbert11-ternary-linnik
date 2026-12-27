# Effective Hilbert's 11th Problem over Totally Real Fields, Ramanujan's Ternary Form, Rouse's 451-Theorem, the 913 Regular Ternary Forms, Optimal-Rate Linnik on $S^2$, and Dual-Regime Supersingular CM Equidistribution

**Author:** Minh Khoa Pham (`Independent researcher`) · **Date:** December 2026 · **License:** CC BY 4.0  
**Repository:** [`effective-hilbert11-ternary-linnik`](https://github.com/robertkohahimn/effective-hilbert11-ternary-linnik)  
**Companion Engine:** Paper I — Uniform Explicit $\mathrm{GL}_n(\mathbb{A}_K)$ Lindelöf & Rank-Independent Adjoint Lower Bounds ([`hexagon:2612.09328`](https://hexagonmath.org/abs/2612.09328))

## Headline Results (5-Theorem Architecture)

Operating strictly within the holomorphic regular-algebraic polarizable automorphic domain (zero Maass forms) under OpenAI's December 25, 2026 Generalized Riemann Hypothesis for regular algebraic polarizable cuspidal representations of $\mathrm{GL}_2(\mathbb{A}_F)$ and their Rankin–Selberg convolutions (`[OAI-VII]` Theorem 9.17) and December 11, 2026 Extended Riemann Hypothesis (`[OAI-ERH]` Theorem 1.1 & Corollary 1.2), coupled with Paper I (`hexagon:2612.09328`, Theorems 1.2 & 1.3):

1. **Theorem 1.1 (Effective Hilbert's 11th Problem over All Totally Real Fields):**
   - For every totally real number field $F$ and every totally positive-definite integral ternary quadratic $\mathcal{O}_F$-lattice $(L, Q)$, every locally represented $n \in \mathcal{O}_F^+$ outside the finitely many computable spinor-exceptional square classes with bounded valuation $v_{\mathfrak{p}}(n) \le B$ at the finite set of anisotropic primes $\mathfrak{p} \in S_{\mathrm{aniso}}(L)$ satisfies
     $$r_L(n) = r_{\operatorname{spn}(L)}(n)\left(1 + O_{L, B}\!\left(\mathbf{N}_{F/\mathbb{Q}}(n)^{-1/4} \exp\!\left(\left(\frac{\log 2}{2} + o(1)\right)\frac{\log \mathbf{N}_{F/\mathbb{Q}}(n)}{\log\log \mathbf{N}_{F/\mathbb{Q}}(n)}\right)\right)\right),$$
     with completely effective implied constants and representation threshold $\mathbf{N}_{F/\mathbb{Q}}(n) \ge C_{\mathrm{eff}}(L, B)$: Siegel zeros are eliminated via `[OAI-ERH]`, and ramified local Whittaker/Bessel factors $c_v$, Petersson norms $\|g_j\|^2$, and $L(1, \operatorname{Ad}\pi_j)$ in the Baruch–Mao formula (*GAFA* 2007) cancel identically via a basepoint ratio on each local square class at $v \mid 2 d_F \mathfrak{d}_L$ for adelic Fourier coefficients indexed by narrow ideal class representatives in $\mathrm{Cl}^+(F)$.

2. **Theorem 1.2 (Complete Resolution of Ramanujan's Ternary Form $x^2 + y^2 + 10z^2$):**
   - Discharging the GRH hypothesis of Ono–Soundararajan (*Invent. Math.* 1997, conductor-$20$ elliptic curve `20a1` / LMFDB `20.a4`, $X_0(20)$: $y^2 = x^3 + x^2 + 4x + 4$, $\Delta = -6400$, newform $\eta(2z)^2\eta(10z)^2$, Galway's finite check to $2\times 10^{10}$) and combining with Dickson (*Bull. AMS* 1927) classifies all positive integers: every positive integer not of the even form $4^\lambda(16\mu + 6)$ is represented by $x^2 + y^2 + 10z^2$ except the exact $18$ odd integers
     $$\{3, 7, 21, 31, 33, 43, 67, 79, 87, 133, 217, 219, 223, 253, 307, 391, 679, 2719\}.$$

3. **Theorem 1.3 (Rouse's 451-Theorem and Complete Classification of All 913 Regular Ternary Forms):**
   - **(a) Rouse's 451-Theorem:** Discharging the GRH hypothesis for Conjecture 1 in Jeremy Rouse (`arXiv:1111.0979`, *Amer. J. Math.* **136** (2014), 1693–1745) and applying his unconditional 451-theorem reduction (Theorem 2) proves that Kaplansky's three remaining ternary forms ($x^2+2y^2+5z^2+xz$ disc $38$, $x^2+3y^2+6z^2+xy+2yz$ disc $62$, $x^2+3y^2+7z^2+xy+xz$ disc $74$) represent all positive odd integers, establishing that a positive-definite integer-valued quadratic form represents all positive odd integers if and only if it represents the $46$ odd squarefree integers $\le 451$.
   - **(b) Complete Classification of All 913 Primitive Regular Ternary Forms:** Discharging the GRH hypothesis of Robert J. Lemke Oliver (*Bull. London Math. Soc.* **46** (2014), 1237–1247) for the final $14$ candidates and combining with Jagy–Kaplansky–Schiemann (*Mathematika* 1997, $891$ forms) and Oh (*Acta Arith.* **147** (2011), $8$ forms) completes the classification of all $913$ primitive positive-definite integral regular ternary quadratic forms (distinct from the $29$ spinor-regular non-regular forms of Earnest–Haensch 2019).

4. **Theorem 1.4 (Optimal-Rate Linnik's Problem on $S^2$, Covering Radius $n^{-1/8+\varepsilon}$, and Planck-Scale $L^2$-Variance):**
   - Using purely holomorphic Shimura lifts in $S_{2\ell+2}^{\mathrm{new}}(\Gamma_0(2))$ via $B_{2,\infty}$ ($\mathcal{H}_\ell(S^2)^{A_4} \cong S_{2\ell+2}^{\mathrm{new}}(\Gamma_0(2))$, $\dim \mathcal{H}_\ell^{\mathrm{O}(3,\mathbb{Z})} \asymp \ell$), proves optimal smooth equidistribution with error $O_f(n^{-1/4}\exp((\frac{\log 2}{2} + o(1))\frac{\log n}{\log\log n}))$, unconditionally (relative to `[OAI-VII, OAI-ERH]`) discharges the Bourgain–Rudnick–Sarnak (2017) GLH pointwise covering radius $r_{\mathrm{cov}}(n) \ll_\varepsilon n^{-1/8+\varepsilon} = N_n^{-1/4+\varepsilon}$ (explicitly accounting for $\dim \asymp \ell$), and obtains almost-everywhere sharp-cap equidistribution down to the Planck scale $r \gg_\varepsilon n^{-1/4+\varepsilon} = N_n^{-1/2+\varepsilon}$ via $L^2$-variance.

5. **Theorem 1.5 (Dual-Regime Effective Supersingular CM Equidistribution and Ben Kane's Algorithm):**
   - Combining Gross's formula (1987, Prop. 11.2, inert $p \nmid D$, $c_{p,D} = 1$) and its ramified Gross–Waldspurger extension (Zhang 2001 / Martin–Whitehouse 2009 / Kane 2009, ramified $p \mid D$, $c_{p,D} = 2$), exact Brandt-module subset Parseval ($\|v_A^\perp\|^2 = M_p\mu(A)(1-\mu(A))$), and Paper I Theorem 1.3(c) on $S_2(\Gamma_0(p))$ establishes, for every fixed $\delta > 0$ and $p \ge p_0(\delta, c_0)$, continuous subset equidistribution on $\mathrm{SS}(p)$ for mass $\mu(A) \ge c_0 p^{-\theta}$ ($\theta \in [0, 1]$) at threshold $D \ge p^{2+2\theta}\exp(((6+4\theta)\log 2 + \delta)\frac{\log p}{\log\log p})$:
     - **100% pointwise surjectivity ($\theta = 1$):** $D \ge p^4\exp((10\log 2 + \delta)\frac{\log p}{\log\log p})$ ($D > C_{\mathrm{eff}}(\varepsilon) p^{4+\varepsilon}$);
     - **Macroscopic equidistribution & density-$1$ surjectivity ($\theta = 0$):** sharp pigeonhole threshold $D \ge p^2\exp((6\log 2 + \delta)\frac{\log p}{\log\log p})$ ($D > C_{\mathrm{eff}}(\varepsilon) p^{2+\varepsilon}$);
     - **Ben Kane (2009, *JTNB*):** unconditionally (relative to `[OAI-VII, OAI-ERH]`) discharges GRH in Kane's CM-lifting algorithm for every prime $p$.

## Explicit Non-Claims

- No Maass-dependent $X_0(N)$ Heegner equidistribution or Blomer–Brumley–Khayutin (2026) mixing conjecture is claimed.
- No $n^{-1/6+\varepsilon}$ or $n^{-1/4+\varepsilon}$ pointwise covering radius on $S^2$ is claimed (strictly $n^{-1/8+\varepsilon} = N_n^{-1/4+\varepsilon}$ pointwise, $n^{-1/4+\varepsilon}$ in $L^2$-variance).
- No $p^{2+\varepsilon}$ pointwise surjectivity onto all of $\mathrm{SS}(p)$ is claimed (strictly $p^{4+\varepsilon}$ pointwise vs. $p^{2+\varepsilon}$ macroscopic/density-$1$).
- Euler's $65$ idoneal numbers (already settled by Liang, `hexagon:2611.00500v1`) are not claimed.

## Repository Layout & Verification

- `main.tex` — Complete single-file pure-ASCII `amsart` manuscript (inline bibliography, zero external dependencies).
- `anc/verify_hilbert11_ternary_linnik.py` — Pure standard-library Python deterministic verification suite (**20,149 checks, 0 failures**):
  ```bash
  python3 anc/verify_hilbert11_ternary_linnik.py
  ```
- `lean/Hilbert11TernaryLinnik.lean` & `lean/lean-toolchain` (`leanprover/lean4:v4.33.1`) — Standalone zero-import core Lean 4.33.1 formalization (**91 public theorem declarations**: **59** ordered-ring, ordered-domain, and Cauchy–Schwarz foundation lemmas + **32** public domain theorems, with **5** private helpers, for **96** `theorem` declarations in total; **19** of the **32** public domain theorems and **52** of the **59** foundation lemmas depend on zero axioms; zero `sorry`, zero `native_decide`, zero warnings under `-DwarningAsError=true`, standard axioms only):
  ```bash
  cd lean && lean -DwarningAsError=true Hilbert11TernaryLinnik.lean
  ```
