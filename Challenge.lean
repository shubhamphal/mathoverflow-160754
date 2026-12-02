module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Challenge definitions and theorems for MathOverflow 160754

Pure-Mathlib statement module for Question 3 of Juan-Carlos Alvarez Paiva's MathOverflow post
160754 ("An affine invariant of convex bodies", March 18, 2014): ellipses maximize the `GL(2, ℝ)`
Haar measure of `λ`-almost-symmetries among all compact convex bodies `K ⊆ ℝ²` containing the
origin in their interior, together with the orientation-preserving and orientation-reversing
bounds, closed-form disk and ellipse Haar measures, the sharp 2D de Sitter slab inequality, the
sharp periodic circle-cotangent inequality, and Schmidt's 2D hyperbolic isodiametric inequality.
-/

@[expose] public section

namespace Mathoverflow160754

open MeasureTheory Set Real
open scoped Pointwise ENNReal

/-- Hyperbolic area `∫⁻_E y⁻² dx dy` in the upper half-plane `ℍ²`. -/
noncomputable def hypArea (E : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  ∫⁻ p in E, ENNReal.ofReal ((p.2 ^ 2)⁻¹)

/-- Squared chordal hyperbolic distance `4 sinh²(d_ℍ(p, q) / 2)` on `ℍ²`. -/
noncomputable def hypDistSq (p q : ℝ × ℝ) : ℝ :=
  ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) / (p.2 * q.2)

/-- Closed hyperbolic disk of radius `arcsinh S` around `(0, 1)`. -/
noncomputable def hypDisk (S : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ hypDistSq p (0, 1) ≤ 2 * (√(1 + S ^ 2) - 1)}

/-- Cylindrical coordinates `(φ, z) ↦ (√(1 + z²) cos φ, √(1 + z²) sin φ, z)` on `dS²`. -/
noncomputable def dsCyl (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (√(1 + p.2 ^ 2) * Real.cos p.1, √(1 + p.2 ^ 2) * Real.sin p.1, p.2)

/-- Minkowski bilinear form `w₁ w₁' + w₂ w₂' - w₃ w₃'` on `ℝ^{2,1}`. -/
def lorentzIP (w w' : ℝ × ℝ × ℝ) : ℝ :=
  w.1 * w'.1 + w.2.1 * w'.2.1 - w.2.2 * w'.2.2

/-- The closed Euclidean unit disk in `ℝ²`. -/
def disk : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1}

/-- `R(K, λ)`: matrices `A` with `λ⁻¹ • K ⊆ A(K) ⊆ λ • K`. -/
def Rset (K : Set (Fin 2 → ℝ)) (lam : ℝ) : Set (Fin 2 → Fin 2 → ℝ) :=
  {A | lam⁻¹ • K ⊆ (fun x => (Matrix.of A).mulVec x) '' K ∧
    (fun x => (Matrix.of A).mulVec x) '' K ⊆ lam • K}

/-- `ρ(K, λ)`: the `GL(2, ℝ)` Haar measure `∫⁻_{R(K, λ)} |det A|⁻² dA`. -/
noncomputable def rho (K : Set (Fin 2 → ℝ)) (lam : ℝ) : ENNReal :=
  ∫⁻ A in Rset K lam, ENNReal.ofReal (|(Matrix.of A).det| ^ 2)⁻¹

/-- Orientation-preserving component `R⁺(K, λ)`. -/
def RsetPos (K : Set (Fin 2 → ℝ)) (lam : ℝ) : Set (Fin 2 → Fin 2 → ℝ) :=
  {A ∈ Rset K lam | 0 < (Matrix.of A).det}

/-- Orientation-reversing component `R⁻(K, λ)`. -/
def RsetNeg (K : Set (Fin 2 → ℝ)) (lam : ℝ) : Set (Fin 2 → Fin 2 → ℝ) :=
  {A ∈ Rset K lam | (Matrix.of A).det < 0}

/-- `GL⁺(2, ℝ)` Haar measure `ρ⁺(K, λ)`. -/
noncomputable def rhoPos (K : Set (Fin 2 → ℝ)) (lam : ℝ) : ENNReal :=
  ∫⁻ A in RsetPos K lam, ENNReal.ofReal (|(Matrix.of A).det| ^ 2)⁻¹

/-- `GL⁻(2, ℝ)` Haar measure `ρ⁻(K, λ)`. -/
noncomputable def rhoNeg (K : Set (Fin 2 → ℝ)) (lam : ℝ) : ENNReal :=
  ∫⁻ A in RsetNeg K lam, ENNReal.ofReal (|(Matrix.of A).det| ^ 2)⁻¹

/-- Affirmative resolution of MathOverflow 160754, Question 3. -/
theorem mathoverflow_160754 :
    ∀ (K : Set (Fin 2 → ℝ)), Convex ℝ K → IsCompact K → (0 : Fin 2 → ℝ) ∈ interior K →
      ∀ lam : ℝ, 1 ≤ lam → rho K lam ≤ rho disk lam := by
  sorry

theorem rhoPos_le (K : Set (Fin 2 → ℝ)) (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (h0 : (0 : Fin 2 → ℝ) ∈ interior K) (lam : ℝ) (hlam : 1 ≤ lam) :
    rhoPos K lam ≤ rhoPos disk lam := by
  sorry

theorem rhoNeg_le (K : Set (Fin 2 → ℝ)) (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (h0 : (0 : Fin 2 → ℝ) ∈ interior K) (lam : ℝ) (hlam : 1 ≤ lam) :
    rhoNeg K lam ≤ rhoNeg disk lam := by
  sorry

theorem rho_disk (lam : ℝ) (hlam : 1 ≤ lam) :
    rho disk lam =
      ENNReal.ofReal (4 * π ^ 2 * (lam ^ 2 - (lam ^ 2)⁻¹ - 4 * Real.log lam)) := by
  sorry

theorem rhoPos_disk (lam : ℝ) (hlam : 1 ≤ lam) :
    rhoPos disk lam =
      ENNReal.ofReal (2 * π ^ 2 * (lam ^ 2 - (lam ^ 2)⁻¹ - 4 * Real.log lam)) := by
  sorry

theorem rhoNeg_disk (lam : ℝ) (hlam : 1 ≤ lam) :
    rhoNeg disk lam =
      ENNReal.ofReal (2 * π ^ 2 * (lam ^ 2 - (lam ^ 2)⁻¹ - 4 * Real.log lam)) := by
  sorry

theorem rho_ellipse (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.det ≠ 0)
    (lam : ℝ) (hlam : 1 ≤ lam) :
    rho (S.mulVec '' disk) lam =
      ENNReal.ofReal (4 * π ^ 2 * (lam ^ 2 - (lam ^ 2)⁻¹ - 4 * Real.log lam)) := by
  sorry

theorem rho_linear_image (K : Set (Fin 2 → ℝ)) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : S.det ≠ 0) (lam : ℝ) :
    rho (S.mulVec '' K) lam = rho K lam := by
  sorry

theorem rhoPos_linear_image (K : Set (Fin 2 → ℝ)) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : S.det ≠ 0) (lam : ℝ) :
    rhoPos (S.mulVec '' K) lam = rhoPos K lam := by
  sorry

theorem rhoNeg_linear_image (K : Set (Fin 2 → ℝ)) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : S.det ≠ 0) (lam : ℝ) :
    rhoNeg (S.mulVec '' K) lam = rhoNeg K lam := by
  sorry

theorem de_sitter_slab_ineq {F : Set (ℝ × ℝ)} {H : ℝ}
    (hFm : MeasurableSet F) (hFsub : F ⊆ Ico 0 (2 * π) ×ˢ univ) (hH : 0 ≤ H)
    (hlip : ∀ p ∈ F, ∀ q ∈ F, |lorentzIP (dsCyl p) (dsCyl q)| ≤ 1 + 2 * H ^ 2) :
    volume F ≤ ENNReal.ofReal (4 * π * H) := by
  sorry

theorem de_sitter_slab_disk {H : ℝ} (hH : 0 ≤ H) :
    (∀ p ∈ Ico (0 : ℝ) (2 * π) ×ˢ Icc (-H) H,
     ∀ q ∈ Ico (0 : ℝ) (2 * π) ×ˢ Icc (-H) H,
       |lorentzIP (dsCyl p) (dsCyl q)| ≤ 1 + 2 * H ^ 2) ∧
    volume (Ico (0 : ℝ) (2 * π) ×ˢ Icc (-H) H) = ENNReal.ofReal (4 * π * H) := by
  sorry

theorem circle_cotangent_ineq {c : ℝ → ℝ} {H M : ℝ}
    (hH : 0 ≤ H) (hM : 0 < M) (hper : ∀ u, c (u + π) = c u) (hbdd : ∀ u, |c u| ≤ M)
    (hint : IntervalIntegrable c volume 0 π)
    (hcot : ∀ u v, 0 < v - u → v - u < π →
      let q := Real.cos (v - u) / Real.sin (v - u)
      (c u - q) * (c v + q) ≤ H ^ 2 * (1 + q ^ 2)) :
    ∫ u in (0 : ℝ)..π, c u ≤ π * H := by
  sorry

theorem hyperbolic_isodiametric_2d {E : Set (ℝ × ℝ)} {S : ℝ}
    (hEm : MeasurableSet E) (hEsub : ∀ p ∈ E, 0 < p.2) (hS : 0 ≤ S)
    (hdiam : ∀ p ∈ E, ∀ q ∈ E, hypDistSq p q ≤ 4 * S ^ 2) :
    hypArea E ≤ ENNReal.ofReal (2 * π * (√(1 + S ^ 2) - 1)) := by
  sorry

theorem hypArea_disk {S : ℝ} (hS : 0 ≤ S) :
    hypArea (hypDisk S) = ENNReal.ofReal (2 * π * (√(1 + S ^ 2) - 1)) := by
  sorry

end Mathoverflow160754

end
