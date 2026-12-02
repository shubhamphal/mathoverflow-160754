# Ellipses Maximize the Haar Measure of Almost-Symmetries in Dimension 2 (MathOverflow 160754)

**Authors:** Shubham Milind Phal and Gemini (Google DeepMind)  
**License:** Apache-2.0  
**Toolchain:** `leanprover/lean4:v4.35.0-rc2` (Mathlib `v4.35.0-rc2`)

## Overview

This repository provides an affirmative resolution and a self-contained Lean 4 / Mathlib
formalization of Question 3 of Juan-Carlos Alvarez Paiva's MathOverflow post
[160754](https://mathoverflow.net/questions/160754) (*"An affine invariant of convex bodies"*,
asked March 18, 2014; edited March 19, 2014).

For a compact convex body $K \subset \mathbb{R}^2$ with $0 \in \mathrm{int}(K)$ and $\lambda \ge 1$,
define the $\lambda$-almost-symmetry shell and its $\mathrm{GL}(2,\mathbb{R})$ Haar measure by

$$\mathcal{R}(K,\lambda) = \{A \in \mathrm{GL}(2,\mathbb{R}) : \lambda^{-1} K \subseteq A(K) \subseteq \lambda K\}, \qquad \rho(K,\lambda) = \int_{\mathcal{R}(K,\lambda)} \frac{dA}{|\det A|^2}.$$

Let $D = \{x \in \mathbb{R}^2 : x_0^2 + x_1^2 \le 1\}$ be the closed Euclidean unit disk. We prove
that for every compact convex $K \subset \mathbb{R}^2$ with $0 \in \mathrm{int}(K)$ and every
$\lambda \ge 1$,

$$\rho(K,\lambda) \le \rho(D,\lambda) = 4\pi^2\bigl(\lambda^2 - \lambda^{-2} - 4\log\lambda\bigr),$$

with equality for every origin-centered ellipse $E = S(D)$ ($S \in \mathrm{GL}(2,\mathbb{R})$), and
that the orientation-preserving and orientation-reversing components satisfy separately

$$\rho^{+}(K,\lambda) \le \rho^{+}(D,\lambda) = 2\pi^2\bigl(\lambda^2 - \lambda^{-2} - 4\log\lambda\bigr), \qquad \rho^{-}(K,\lambda) \le \rho^{-}(D,\lambda) = 2\pi^2\bigl(\lambda^2 - \lambda^{-2} - 4\log\lambda\bigr).$$

Along the way we establish two standalone sharp inequalities of independent interest:

- **Sharp 2D de Sitter slab inequality** (`Mathoverflow160754.de_sitter_slab_ineq`): in
  area-preserving cylindrical coordinates $\varpi(\varphi, z) = (\sqrt{1+z^2}\cos\varphi,
  \sqrt{1+z^2}\sin\varphi, z)$ on $\mathrm{dS}^2 \subset \mathbb{R}^{2,1}$, every measurable set
  $F \subseteq [0, 2\pi) \times \mathbb{R}$ with pairwise Lorentzian inner products satisfying
  $|\langle \varpi(p), \varpi(q)\rangle_{2,1}| \le 1 + 2 H^2$ ($H \ge 0$) has
  $\mathrm{vol}(F) \le 4\pi H$, attained by $[0, 2\pi) \times [-H, H]$.
- **Sharp circle-cotangent inequality** (`Mathoverflow160754.circle_cotangent_ineq`): for every
  bounded $\pi$-periodic function $c : \mathbb{R} \to \mathbb{R}$ ($|c| \le M$, $M > 0$) that is
  interval-integrable on $[0,\pi]$ and satisfies
  $(c(u) - \cot(v-u))(c(v) + \cot(v-u)) \le H^2(1 + \cot^2(v-u))$ for all $0 < v - u < \pi$
  ($H \ge 0$), one has $\int_0^{\pi} c(u)\,du \le \pi H$.

Both Schmidt's planar hyperbolic isodiametric inequality (1948) and the planar origin-symmetric
Blaschke-Santalo inequality are proved from first principles using only nine fine-grained Mathlib
imports.

## Repository Structure

| Path | Lines | Description |
|---|---:|---|
| `Mathoverflow160754/HyperbolicAndCotangent.lean` | 6,310 | Planar symmetric Blaschke-Santalo and Ermakov-Pinney inequalities, Schmidt's 2D hyperbolic isodiametric inequality (`hypArea_disk`, `hyperbolic_isodiametric_2d`), periodic Riccati monodromy, and sharp circle-cotangent inequality (`circle_cotangent_ineq`) |
| `Mathoverflow160754.lean` | 4,029 | Sharp 2D de Sitter slab inequality (`de_sitter_slab_disk`, `de_sitter_slab_ineq`), `GL(2, R)` invariance (`rho_linear_image`, `rhoPos_linear_image`, `rhoNeg_linear_image`), Haar trace-fiber bounds (`rhoPos_le`, `rhoNeg_le`), exact disk/ellipse measures (`rhoPos_disk`, `rhoNeg_disk`, `rho_disk`, `rho_ellipse`), and main theorem (`mathoverflow_160754`) |
| `Challenge.lean` | 160 | Standalone pure-Mathlib statement module for independent `comparator` verification |
| `Solution.lean` | 3 | Solution entry module importing `Mathoverflow160754` |
| `comparator.json` | 29 | Configuration for kernel + `nanoda` verification of all 15 exported theorems |
| `paper/mathoverflow_160754.tex` / `.pdf` | 23 pp | Self-contained AMS mathematical exposition aligned with the Lean 4 declarations |
| `formalization.yaml` | — | Palomar metadata record (schema `v0.4`) |

## Building and Verification

```bash
lake exe cache get
lake build
```

All fifteen exported theorems depend exclusively on `[propext, Classical.choice, Quot.sound]`, with
zero `sorry`, zero custom axioms, and zero `native_decide`.
