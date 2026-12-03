# Critical 1D Fractional Lieb–Thirring Constants (`ARXM-30154`, Section 5.3)

[![Verify Lean 4](https://github.com/sntntHb/fractional-lieb-thirring-critical-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/fractional-lieb-thirring-critical-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24776965.svg)](https://doi.org/10.5281/zenodo.24776965)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24776964.svg)](https://doi.org/10.5281/zenodo.24776964)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4163](https://img.shields.io/badge/unsolved--science-PR%20%234163-purple.svg)](https://github.com/Okidoki9903/unsolved-science/pull/4163)

This repository resolves the critical one-dimensional fractional Lieb–Thirring one-particle constant question in Section 5.3 (*Lieb–Thirring inequalities for powers of the Laplacian*, lines 1025–1028) of Rupert L. Frank, *The Lieb–Thirring inequalities: Recent results and open problems* ([arXiv:2007.09326v1](https://arxiv.org/abs/2007.09326v1)):

> **Question (Section 5.3, `arXiv:2007.09326v1`):** In dimension $d = 1$ at the critical exponent $\gamma = 1 - 1/(2s)$ ($s > 1/2$), does the optimal constant $L_{1-1/(2s), 1, s}$ coincide with the one-particle constant $L^{(1)}_{1-1/(2s), 1, s} = 1/(2s \sin(\pi/(2s)))$ for $s \in (1/2, 3/2)$?

---

## Summary of Main Results

| Regime | Result | Mechanism |
|---|---|---|
| **All real $s > 1$, settling $s \in (1, 3/2)$** (`two_well_binding_exceeds_one`, `spectral_ratio_exceeds_one_particle`) | **DISPROVED:** $L_{1-1/(2s), 1, s} > L^{(1)}_{1-1/(2s), 1, s}$ | Fourier moment vanishing $\int (1-\cos(\epsilon y))/\epsilon^2 G_s(y;1) dy \to 0$ forces $G_s$ to take a negative minimum $m < 0$ at $y_{\min} > 0$; a two-well potential smoothed by $\phi_\epsilon \in C_c^\infty(\mathbb{R})$ beats $L^{(1)}$. |
| **Rank-2 bound for $s \in (1/2, 1]$** (`rank2_critical_bound`, `quadForm_monotone_entrywise`) | **EQUALITY ($N = 2$):** $L^{(N=2)}_{1-1/(2s), 1, s} = L^{(1)}_{1-1/(2s), 1, s}$ | First-quadrant contour rotation represents $G_s(y;1)$ as a positive decreasing Laplace transform on $[0,\infty)$, yielding exact rank-2 equality. |
| **Endpoint $s = 1$** (`ky_fan_hadamard_majorization`, `abel_summation_majorization`) | **EQUALITY (all $N$)** | Classical Hundertmark–Lieb–Thomas result; for $s \in (1/2, 1)$ and $N \ge 3$, equality remains open. |

---

## Proof Summary

### 1. Disproof for All Real $s > 1$

Because $\widehat{G_s}(\xi) = (|\xi|^{2s} + 1)^{-1} \in H^1(\mathbb{R})$, $G_s(\cdot; 1) \in L^1(\mathbb{R}) \cap C_0(\mathbb{R})$ and for every $\epsilon > 0$,

$$\int_{\mathbb{R}} \frac{1 - \cos(\epsilon y)}{\epsilon^2} G_s(y; 1)\,dy = \frac{\epsilon^{2s - 2}}{1 + \epsilon^{2s}}.$$

For $s > 1$, the right-hand side vanishes as $\epsilon \to 0^+$. By Fatou's lemma, $G_s(\cdot; 1)$ cannot remain nonnegative, so $g_s(y) = G_s(y;1)/G_s(0;1)$ attains a strictly negative minimum $m < 0$ at a smallest positive minimizer $y_{\min} > 0$. Setting $\kappa_2 = (1-m)^{1/(2s-1)} > 1$ and $R = y_{\min}/(2\kappa_2)$ yields a partner $\kappa_1 \in (0, \kappa_2)$ satisfying

$$\frac{\kappa_1^{2s-1} + \kappa_2^{2s-1}}{2} = 1 + \frac{g_s(2\kappa_1 R) - m}{2} > 1.$$

Smoothing $-a(\delta_R + \delta_{-R})$ with an even bump $\phi_\epsilon \in C_c^\infty(\mathbb{R})$ yields parity-orthogonal trial functions $u_+, u_-$ whose Rayleigh quotients tend to $-\kappa_1^{2s}, -\kappa_2^{2s}$, beating $L^{(1)}_{1-1/(2s), 1, s}$ by Courant–Fischer min-max.

### 2. Rank-2 Equality on $s \in (1/2, 1]$

For $s \in (1/2, 1)$, all poles of $(\xi^{2s} + 1)^{-1}$ avoid the open first quadrant, so contour rotation $\xi = i t$ yields

$$G_s(y; 1) = \frac{1}{\pi}\int_0^\infty \frac{\sin(\pi s)\,t^{2s}}{t^{4s} + 2\cos(\pi s)t^{2s} + 1}\,e^{-ty}\,dt > 0,$$

strictly decreasing on $[0, \infty)$, which directly forces $L^{(N=2)}_{1-1/(2s), 1, s} = L^{(1)}_{1-1/(2s), 1, s}$.

---

## Repository Contents

* [FractionalLTCritical.lean](FractionalLTCritical.lean) — Pure Lean 4 (`v4.36.0`) core formalization (1,611 lines, zero external imports, all 9 checked theorems depend strictly on `[propext, Classical.choice, Quot.sound]` or `[]`, instantiated with a constructive quotient $\mathbb{Q}$ model).
* [verify_all.py](verify_all.py) — Independent pure-stdlib Python verifier (696 lines) testing constants, contour kernels, negative minima $y_{\min}$, smooth $C_c^\infty(\mathbb{R})$ Rayleigh and Birman–Schwinger Jacobi ratios for $s \in (1, 3/2)$ and $s \ge 2$, rank-2 bounds on $s \in (1/2, 1)$, and $s = 1$ Ky Fan majorization (exit code `0`).
* [paper/fractional_lt_critical.tex](paper/fractional_lt_critical.tex) — Standalone LaTeX manuscript with complete proofs and 2020–2026 prior-art audit.
* `lean-toolchain`, `CITATION.cff`, `.zenodo.json`, `LICENSE` — Reproducibility and archival metadata.

## Reproducibility

```bash
lean FractionalLTCritical.lean
python verify_all.py
```
