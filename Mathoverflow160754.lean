module

public import Mathoverflow160754.HyperbolicAndCotangent

/-!
# Ellipses maximize the Haar measure of almost-symmetries in dimension 2

This file resolves Question 3 of Juan-Carlos Alvarez Paiva's MathOverflow post 160754
("An affine invariant of convex bodies", asked March 18, 2014): for every compact convex body
`K ⊆ ℝ²` containing the origin in its interior and every `λ ≥ 1`, letting
`R(K, λ) = {A ∈ GL(2, ℝ) : λ⁻¹ • K ⊆ A(K) ⊆ λ • K}` and
`ρ(K, λ) = ∫⁻_{R(K, λ)} |det A|⁻² dA`, one has `ρ(K, λ) ≤ ρ(D, λ)`, where `D` is the closed
Euclidean unit disk (and, by `GL(2, ℝ)` invariance, every origin-centered ellipse attains
equality). Moreover, `ρ(D, λ) = 4 π² (λ² - λ⁻² - 4 log λ)` and the inequality holds separately
on the orientation-preserving and orientation-reversing components of `GL(2, ℝ)`, with
`ρ⁺(D, λ) = ρ⁻(D, λ) = 2 π² (λ² - λ⁻² - 4 log λ)`.

Building on `Mathoverflow160754.HyperbolicAndCotangent` (Parts I--III: 2D symmetric
Blaschke-Santalo and Ermakov-Pinney inequalities, Schmidt's 2D hyperbolic isodiametric inequality,
and the sharp circle-cotangent inequality via `SL(2, ℝ)` periodic Riccati monodromy), this module
proves Part IV (the sharp 2D de Sitter slab inequality `de_sitter_slab_ineq` and
`de_sitter_slab_disk`) and Part V (origin-symmetrization, radial/layer-cake reduction,
trace-fiber disintegration of `GL(2, ℝ)` Haar measure, `rhoPos_le`, `rhoNeg_le`, `rhoPos_disk`,
`rhoNeg_disk`, `rho_disk`, `rho_ellipse`, and `mathoverflow_160754`).
-/

@[expose] public section

namespace Mathoverflow160754

open MeasureTheory Metric Set Filter Real
open scoped Pointwise ENNReal Topology Matrix

/-! ### Part IV: Sharp 2D de Sitter slab inequality -/

/-- Cylindrical parametrization `(φ, z) ↦ (√(1 + z²) cos φ, √(1 + z²) sin φ, z)` of the
two-dimensional de Sitter hyperboloid `w₁² + w₂² - w₃² = 1` in `ℝ^{2,1}`, in which the
`O⁺(2, 1)`-invariant Lorentzian area measure is `dφ dz` on `[0, 2π) × ℝ`. -/
noncomputable def dsCyl (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (√(1 + p.2 ^ 2) * Real.cos p.1, √(1 + p.2 ^ 2) * Real.sin p.1, p.2)

/-- The Minkowski bilinear form `⟨w, w'⟩_{2,1} = w₁ w₁' + w₂ w₂' - w₃ w₃'` on `ℝ^{2,1}`. -/
def lorentzIP (w w' : ℝ × ℝ × ℝ) : ℝ :=
  w.1 * w'.1 + w.2.1 * w'.2.1 - w.2.2 * w'.2.2

/-- The symmetric de Sitter slab `[0, 2π) × [-H, H]` satisfies `|⟨w, w'⟩_{2,1}| ≤ 1 + 2 H²`
pairwise and has invariant measure `4 π H`. -/
theorem de_sitter_slab_disk {H : ℝ} (hH : 0 ≤ H) :
    (∀ p ∈ Ico (0 : ℝ) (2 * π) ×ˢ Icc (-H) H,
     ∀ q ∈ Ico (0 : ℝ) (2 * π) ×ˢ Icc (-H) H,
       |lorentzIP (dsCyl p) (dsCyl q)| ≤ 1 + 2 * H ^ 2) ∧
    volume (Ico (0 : ℝ) (2 * π) ×ˢ Icc (-H) H) = ENNReal.ofReal (4 * π * H) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ1, z1⟩ ⟨_, hz1⟩ ⟨φ2, z2⟩ ⟨_, hz2⟩
    have hid : lorentzIP (dsCyl (φ1, z1)) (dsCyl (φ2, z2)) =
        √(1 + z1 ^ 2) * √(1 + z2 ^ 2) * Real.cos (φ1 - φ2) - z1 * z2 := by
      dsimp [lorentzIP, dsCyl]; rw [Real.cos_sub]; ring
    have hz1_sq : z1 ^ 2 ≤ H ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hH]; exact abs_le.mpr hz1)
    have hz2_sq : z2 ^ 2 ≤ H ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hH]; exact abs_le.mpr hz2)
    have hprod : √(1 + z1 ^ 2) * √(1 + z2 ^ 2) ≤ 1 + H ^ 2 :=
      (mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
        (by positivity) (by positivity)).trans_eq (Real.mul_self_sqrt (by positivity))
    have h1 : |√(1 + z1 ^ 2) * √(1 + z2 ^ 2) * Real.cos (φ1 - φ2)| ≤ 1 + H ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans (by linarith)
    have h2 : |z1 * z2| ≤ H ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (abs_le.mpr hz1) (abs_le.mpr hz2) (abs_nonneg _) hH
    rw [hid]; exact (abs_sub_le_add _ _).trans (by linarith)
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc,
      sub_zero, sub_neg_eq_add, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring

private noncomputable def dsNull (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-Real.sin (2 * p.1) * p.2 - Real.cos (2 * p.1),
   Real.cos (2 * p.1) * p.2 - Real.sin (2 * p.1),
   -p.2)

private lemma lorentzIP_dsNull (u c1 v c2 : ℝ) :
    lorentzIP (dsNull (u, c1)) (dsNull (v, c2)) =
      1 - 2 * ((c1 * c2 + 1) * Real.sin (v - u) ^ 2 +
        (c1 - c2) * Real.sin (v - u) * Real.cos (v - u)) := by
  have hcos : Real.cos (2 * v) * Real.cos (2 * u) + Real.sin (2 * v) * Real.sin (2 * u) =
      1 - 2 * Real.sin (v - u) ^ 2 := by
    rw [← Real.cos_sub, show 2 * v - 2 * u = 2 * (v - u) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.cos_sq_add_sin_sq (v - u)
  have hsin : Real.sin (2 * v) * Real.cos (2 * u) - Real.cos (2 * v) * Real.sin (2 * u) =
      2 * Real.sin (v - u) * Real.cos (v - u) := by
    rw [← Real.sin_sub, show 2 * v - 2 * u = 2 * (v - u) by ring, Real.sin_two_mul]
  dsimp [lorentzIP, dsNull]
  linear_combination (c1 * c2 + 1) * hcos + (c2 - c1) * hsin

private lemma lorentzIP_dsNull_iff {u c1 v c2 H : ℝ} (hsin : Real.sin (v - u) ≠ 0) :
    |lorentzIP (dsNull (u, c1)) (dsNull (v, c2))| ≤ 1 + 2 * H ^ 2 ↔
      (let q := Real.cos (v - u) / Real.sin (v - u);
       -(1 + H ^ 2) * (1 + q ^ 2) ≤ (c1 - q) * (c2 + q) ∧
         (c1 - q) * (c2 + q) ≤ H ^ 2 * (1 + q ^ 2)) := by
  dsimp only
  set q : ℝ := Real.cos (v - u) / Real.sin (v - u)
  have hsq_pos : 0 < Real.sin (v - u) ^ 2 := sq_pos_of_ne_zero hsin
  have hid : lorentzIP (dsNull (u, c1)) (dsNull (v, c2)) =
      -1 - 2 * (c1 - q) * (c2 + q) * Real.sin (v - u) ^ 2 := by
    rw [lorentzIP_dsNull]; dsimp [q]
    have hcs := Real.sin_sq_add_cos_sq (v - u)
    field_simp; linear_combination -2 * hcs
  rw [hid, abs_le, one_add_cot_sq hsin]
  constructor
  · rintro ⟨hlo, hhi⟩; constructor
    · have hm := mul_le_mul_of_nonneg_right
        (show -(1 + H ^ 2) ≤ (c1 - q) * (c2 + q) * Real.sin (v - u) ^ 2 by linarith)
        (inv_nonneg.mpr hsq_pos.le)
      rwa [mul_assoc, mul_inv_cancel₀ hsq_pos.ne', mul_one] at hm
    · have hm := mul_le_mul_of_nonneg_right
        (show (c1 - q) * (c2 + q) * Real.sin (v - u) ^ 2 ≤ H ^ 2 by linarith)
        (inv_nonneg.mpr hsq_pos.le)
      rwa [mul_assoc, mul_inv_cancel₀ hsq_pos.ne', mul_one] at hm
  · rintro ⟨hlo, hhi⟩
    have m1 := mul_le_mul_of_nonneg_right hlo hsq_pos.le
    have m2 := mul_le_mul_of_nonneg_right hhi hsq_pos.le
    rw [mul_assoc (-(1 + H ^ 2)), inv_mul_cancel₀ hsq_pos.ne', mul_one] at m1
    rw [mul_assoc (H ^ 2), inv_mul_cancel₀ hsq_pos.ne', mul_one] at m2
    constructor <;> linarith

/-- One-dimensional interval-intersection compatibility on de Sitter null fibers. -/
private lemma ds_fiber_interval_nonempty {H M : ℝ} (hH : 0 < H) (hM : 0 < M)
    {G : Set (ℝ × ℝ)} (hGsub : G ⊆ Ico 0 π ×ˢ Icc (-M) M)
    (hGrel : ∀ p ∈ G, ∀ p' ∈ G, |lorentzIP (dsNull p) (dsNull p')| ≤ 1 + 2 * H ^ 2)
    (u0 : ℝ) (hu0 : u0 ∈ Ico 0 π) :
    ∃ x0 ∈ Icc (-M) M,
      ∀ p ∈ G, |lorentzIP (dsNull p) (dsNull (u0, x0))| ≤ 1 + 2 * H ^ 2 := by
  have hsin_ne : ∀ {a b : ℝ}, a ∈ Ico 0 π → b ∈ Ico 0 π → a ≠ b → Real.sin (b - a) ≠ 0 := by
    intro a b ha hb hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha.1, hb.2])).ne'
    · rw [show b - a = -(a - b) by ring, Real.sin_neg]
      exact neg_ne_zero.mpr
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hb.1, ha.2])).ne'
  let lo : ℝ → ℝ → ℝ := fun q c =>
    if q < c then max (-M) (-q - (1 + H ^ 2) * (1 + q ^ 2) / (c - q))
    else if c < q then max (-M) (-q - H ^ 2 * (1 + q ^ 2) / (q - c))
    else -M
  let hi : ℝ → ℝ → ℝ := fun q c =>
    if q < c then min M (-q + H ^ 2 * (1 + q ^ 2) / (c - q))
    else if c < q then min M (-q + (1 + H ^ 2) * (1 + q ^ 2) / (q - c))
    else M
  have hmem_back : ∀ (q c x : ℝ), lo q c ≤ x → x ≤ hi q c →
      -(1 + H ^ 2) * (1 + q ^ 2) ≤ (c - q) * (x + q) ∧
        (c - q) * (x + q) ≤ H ^ 2 * (1 + q ^ 2) := by
    intro q c x h1 h2; dsimp only [lo, hi] at h1 h2
    by_cases g1 : q < c
    · rw [if_pos g1, max_le_iff] at h1; rw [if_pos g1, le_min_iff] at h2
      have hd : 0 < c - q := sub_pos.mpr g1
      constructor
      · have : -((1 + H ^ 2) * (1 + q ^ 2)) / (c - q) ≤ x + q := by
          rw [neg_div]; linarith [h1.2]
        rw [div_le_iff₀ hd] at this; linarith
      · have : x + q ≤ H ^ 2 * (1 + q ^ 2) / (c - q) := by linarith [h2.2]
        rw [le_div_iff₀ hd] at this; linarith
    · rw [if_neg g1] at h1 h2
      by_cases g2 : c < q
      · rw [if_pos g2, max_le_iff] at h1; rw [if_pos g2, le_min_iff] at h2
        have hd : 0 < q - c := sub_pos.mpr g2
        constructor
        · have : x + q ≤ (1 + H ^ 2) * (1 + q ^ 2) / (q - c) := by linarith [h2.2]
          rw [le_div_iff₀ hd] at this; linarith
        · have : -(H ^ 2 * (1 + q ^ 2)) / (q - c) ≤ x + q := by
            rw [neg_div]; linarith [h1.2]
          rw [div_le_iff₀ hd] at this; linarith
      · rw [show c = q by linarith, sub_self, zero_mul]
        exact ⟨by nlinarith [sq_nonneg q], by positivity⟩
  have hsingle : ∀ (q c : ℝ), |c| ≤ M → -M ≤ hi q c ∧ lo q c ≤ M := by
    intro q c hc
    have ⟨hc1, hc2⟩ := abs_le.mp hc
    dsimp only [lo, hi]
    by_cases g1 : q < c
    · rw [if_pos g1, if_pos g1, le_min_iff, max_le_iff]
      have ht : 0 < c - q := sub_pos.mpr g1
      refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩⟩
      · suffices 0 ≤ M - q + H ^ 2 * (1 + q ^ 2) / (c - q) by linarith
        rw [add_div' _ _ _ ht.ne']
        refine div_nonneg ?_ ht.le
        have : 0 ≤ (M - c) * (c - q) := mul_nonneg (by linarith) ht.le
        have : 0 < H ^ 2 * (1 + q ^ 2) := by positivity
        nlinarith [sq_nonneg (c - q)]
      · suffices 0 ≤ M + q + (1 + H ^ 2) * (1 + q ^ 2) / (c - q) by linarith
        rw [add_div' _ _ _ ht.ne']
        refine div_nonneg ?_ ht.le
        have : 0 ≤ (M - c) * (c - q) := mul_nonneg (by linarith) ht.le
        have : 0 < H ^ 2 * (1 + q ^ 2) := by positivity
        nlinarith [sq_nonneg c]
    · rw [if_neg g1, if_neg g1]
      by_cases g2 : c < q
      · rw [if_pos g2, if_pos g2, le_min_iff, max_le_iff]
        have ht : 0 < q - c := sub_pos.mpr g2
        refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩⟩
        · suffices 0 ≤ M - q + (1 + H ^ 2) * (1 + q ^ 2) / (q - c) by linarith
          rw [add_div' _ _ _ ht.ne']
          refine div_nonneg ?_ ht.le
          have : 0 ≤ (M + c) * (q - c) := mul_nonneg (by linarith) ht.le
          have : 0 < H ^ 2 * (1 + q ^ 2) := by positivity
          nlinarith [sq_nonneg c]
        · suffices 0 ≤ M + q + H ^ 2 * (1 + q ^ 2) / (q - c) by linarith
          rw [add_div' _ _ _ ht.ne']
          refine div_nonneg ?_ ht.le
          have : 0 ≤ (M + c) * (q - c) := mul_nonneg (by linarith) ht.le
          have : 0 < H ^ 2 * (1 + q ^ 2) := by positivity
          nlinarith [sq_nonneg (q - c)]
      · rw [if_neg g2, if_neg g2]; exact ⟨by linarith, by linarith⟩
  have hpair : ∀ p1 ∈ G, ∀ p2 ∈ G, p1.1 ≠ u0 → p2.1 ≠ u0 →
      lo (Real.cos (u0 - p1.1) / Real.sin (u0 - p1.1)) p1.2 ≤
        hi (Real.cos (u0 - p2.1) / Real.sin (u0 - p2.1)) p2.2 := by
    rintro ⟨u1, c1⟩ hp1 ⟨u2, c2⟩ hp2 hu1 hu2
    dsimp only
    set q1 := Real.cos (u0 - u1) / Real.sin (u0 - u1)
    set q2 := Real.cos (u0 - u2) / Real.sin (u0 - u2)
    have hs1 := hsingle q1 c1 (abs_le.mpr (hGsub hp1).2)
    have hs2 := hsingle q2 c2 (abs_le.mpr (hGsub hp2).2)
    by_cases hu12 : u1 = u2
    · subst hu12
      change lo q1 c1 ≤ hi q1 c2
      have hs2' : -M ≤ hi q1 c2 := hs2.1
      by_cases g1 : q1 < c1
      · by_cases g2 : q1 < c2
        · have hs1r := hs1.2; dsimp only [lo] at hs1r; rw [if_pos g1] at hs1r
          dsimp only [lo, hi] at hs2' ⊢
          rw [if_pos g1]; rw [if_pos g2] at hs2' ⊢
          rw [max_le_iff, le_min_iff, le_min_iff]
          refine ⟨⟨by linarith, (le_min_iff.mp hs2').2⟩, ⟨(max_le_iff.mp hs1r).2, ?_⟩⟩
          have : 0 < (1 + H ^ 2) * (1 + q1 ^ 2) / (c1 - q1) := div_pos (by positivity) (by linarith)
          have : 0 < H ^ 2 * (1 + q1 ^ 2) / (c2 - q1) := div_pos (by positivity) (by linarith)
          linarith
        · by_cases g2' : c2 < q1
          · have hs1r := hs1.2; dsimp only [lo] at hs1r; rw [if_pos g1] at hs1r
            dsimp only [lo, hi] at hs2' ⊢
            rw [if_pos g1]; rw [if_neg g2, if_pos g2'] at hs2' ⊢
            rw [max_le_iff, le_min_iff, le_min_iff]
            refine ⟨⟨by linarith, (le_min_iff.mp hs2').2⟩, ⟨(max_le_iff.mp hs1r).2, ?_⟩⟩
            have : 0 < (1 + H ^ 2) * (1 + q1 ^ 2) / (c1 - q1) :=
              div_pos (by positivity) (by linarith)
            have : 0 < (1 + H ^ 2) * (1 + q1 ^ 2) / (q1 - c2) :=
              div_pos (by positivity) (by linarith)
            linarith
          · dsimp only [hi]; rw [if_neg g2, if_neg g2']; exact hs1.2
      · by_cases g1' : c1 < q1
        · by_cases g2 : q1 < c2
          · have hs1r := hs1.2; dsimp only [lo] at hs1r; rw [if_neg g1, if_pos g1'] at hs1r
            dsimp only [lo, hi] at hs2' ⊢
            rw [if_neg g1, if_pos g1']; rw [if_pos g2] at hs2' ⊢
            rw [max_le_iff, le_min_iff, le_min_iff]
            refine ⟨⟨by linarith, (le_min_iff.mp hs2').2⟩, ⟨(max_le_iff.mp hs1r).2, ?_⟩⟩
            have : 0 < H ^ 2 * (1 + q1 ^ 2) / (q1 - c1) := div_pos (by positivity) (by linarith)
            have : 0 < H ^ 2 * (1 + q1 ^ 2) / (c2 - q1) := div_pos (by positivity) (by linarith)
            linarith
          · by_cases g2' : c2 < q1
            · have hs1r := hs1.2; dsimp only [lo] at hs1r; rw [if_neg g1, if_pos g1'] at hs1r
              dsimp only [lo, hi] at hs2' ⊢
              rw [if_neg g1, if_pos g1']; rw [if_neg g2, if_pos g2'] at hs2' ⊢
              rw [max_le_iff, le_min_iff, le_min_iff]
              refine ⟨⟨by linarith, (le_min_iff.mp hs2').2⟩, ⟨(max_le_iff.mp hs1r).2, ?_⟩⟩
              have : 0 < H ^ 2 * (1 + q1 ^ 2) / (q1 - c1) := div_pos (by positivity) (by linarith)
              have : 0 < (1 + H ^ 2) * (1 + q1 ^ 2) / (q1 - c2) :=
                div_pos (by positivity) (by linarith)
              linarith
            · dsimp only [hi]; rw [if_neg g2, if_neg g2']; exact hs1.2
        · dsimp only [lo]; rw [if_neg g1, if_neg g1']; exact hs2'
    · have hs10 := hsin_ne (hGsub hp1).1 hu0 hu1
      have hs20 := hsin_ne (hGsub hp2).1 hu0 hu2
      have hs12 := hsin_ne (hGsub hp1).1 (hGsub hp2).1 hu12
      set D := q2 - q1
      have hD_ne : D ≠ 0 := fun he => by
        have hct := cot_sub_cot hs20 hs10
        change D = _ at hct
        rw [he, show u0 - u1 - (u0 - u2) = u2 - u1 by ring] at hct
        exact hs12 ((div_eq_zero_iff.mp hct.symm).resolve_right (mul_ne_zero hs20 hs10))
      set q12 := Real.cos (u2 - u1) / Real.sin (u2 - u1)
      have hq12 : q12 = (q1 * q2 + 1) / D := by
        have hs10' : Real.sin (u0 - u1) ≠ 0 := hs10
        have hs20' : Real.sin (u0 - u2) ≠ 0 := hs20
        have hs12' : Real.sin (u2 - u1) ≠ 0 := hs12
        have hsin_eq : Real.sin (u2 - u1) =
            Real.sin (u0 - u1) * Real.cos (u0 - u2) - Real.cos (u0 - u1) * Real.sin (u0 - u2) := by
          rw [← Real.sin_sub]; congr 1; ring
        have hcos_eq : Real.cos (u2 - u1) =
            Real.cos (u0 - u1) * Real.cos (u0 - u2) + Real.sin (u0 - u1) * Real.sin (u0 - u2) := by
          rw [← Real.cos_sub]; congr 1; ring
        have hD_eq : D = Real.sin (u2 - u1) / (Real.sin (u0 - u2) * Real.sin (u0 - u1)) := by
          dsimp [D, q1, q2]; rw [hsin_eq]; field_simp [hs10', hs20']
        rw [hD_eq]; dsimp [q12, q1, q2]
        field_simp [hs10', hs20', hs12']
        rw [hcos_eq]
      set P1 := 1 + q1 ^ 2
      set P2 := 1 + q2 ^ 2
      have hP1 : 0 < P1 := by dsimp [P1]; positivity
      have hP2 : 0 < P2 := by dsimp [P2]; positivity
      have h1q12 : 1 + q12 ^ 2 = P1 * P2 / D ^ 2 := by
        rw [hq12, div_pow, one_add_div (pow_ne_zero 2 hD_ne)]
        congr 1; dsimp [P1, P2, D]; ring
      have ⟨hrel_lo, hrel_hi⟩ := (lorentzIP_dsNull_iff hs12).mp (hGrel _ hp1 _ hp2)
      have hl_id : (c1 - q12) * (c2 + q12) * D ^ 2 =
          (D * (c1 - q1) - P1) * (D * (c2 - q2) + P2) := by
        have h1 : (c1 - q12) * D = D * c1 - (q1 * q2 + 1) := by
          rw [hq12, sub_mul, div_mul_cancel₀ _ hD_ne]; ring
        have h2 : (c2 + q12) * D = D * c2 + (q1 * q2 + 1) := by
          rw [hq12, add_mul, div_mul_cancel₀ _ hD_ne]; ring
        calc (c1 - q12) * (c2 + q12) * D ^ 2
            = ((c1 - q12) * D) * ((c2 + q12) * D) := by ring
          _ = (D * c1 - (q1 * q2 + 1)) * (D * c2 + (q1 * q2 + 1)) := by rw [h1, h2]
          _ = (D * (c1 - q1) - P1) * (D * (c2 - q2) + P2) := by dsimp [P1, P2, D]; ring
      have hrel_hi' : (D * (c1 - q1) - P1) * (D * (c2 - q2) + P2) ≤ H ^ 2 * P1 * P2 := by
        have hm := mul_le_mul_of_nonneg_right hrel_hi (sq_nonneg D)
        rw [hl_id, h1q12, show H ^ 2 * (P1 * P2 / D ^ 2) * D ^ 2 = H ^ 2 * P1 * P2 by
          field_simp] at hm
        exact hm
      have hrel_lo' : -(1 + H ^ 2) * P1 * P2 ≤ (D * (c1 - q1) - P1) * (D * (c2 - q2) + P2) := by
        have hm := mul_le_mul_of_nonneg_right hrel_lo (sq_nonneg D)
        rw [hl_id, h1q12, show -(1 + H ^ 2) * (P1 * P2 / D ^ 2) * D ^ 2 =
          -(1 + H ^ 2) * P1 * P2 by field_simp] at hm
        exact hm
      have hdiv_step : ∀ {α β u v : ℝ}, 0 < u → 0 < v →
          D * u * v ≤ α * v + β * u → -q1 - α / u ≤ -q2 + β / v := by
        intro α β u v hu hv hle
        have : q2 - q1 ≤ β / v + α / u := by
          rw [div_add_div _ _ hv.ne' hu.ne', le_div_iff₀ (mul_pos hv hu)]
          dsimp [D] at hle; linarith
        linarith
      dsimp only [lo, hi]
      by_cases g1 : q1 < c1
      · rw [if_pos g1]
        have hA : 0 < c1 - q1 := sub_pos.mpr g1
        have hs1' := hs1.2; dsimp only [lo] at hs1'; rw [if_pos g1] at hs1'
        by_cases g2 : q2 < c2
        · rw [if_pos g2, max_le_iff, le_min_iff, le_min_iff]
          have hB : 0 < c2 - q2 := sub_pos.mpr g2
          have hs2' := hs2.1; dsimp only [hi] at hs2'; rw [if_pos g2, le_min_iff] at hs2'
          refine ⟨⟨by linarith, hs2'.2⟩, ⟨(max_le_iff.mp hs1').2, hdiv_step hA hB ?_⟩⟩
          rcases lt_or_gt_of_ne hD_ne with hDn | hDp
          · have : D * (c1 - q1) * (c2 - q2) < 0 :=
              mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hDn hA) hB
            linarith [show 0 < (1 + H ^ 2) * P1 * (c2 - q2) + H ^ 2 * P2 * (c1 - q1) by positivity]
          · by_cases hDA : D * (c1 - q1) ≤ P1
            · linarith [mul_le_mul_of_nonneg_right hDA hB.le,
                show 0 < H ^ 2 * P1 * (c2 - q2) + H ^ 2 * P2 * (c1 - q1) by positivity]
            · have hpA : 0 < (1 + H ^ 2) * P2 * (D * (c1 - q1) - P1) :=
                mul_pos (by positivity) (by linarith)
              have hpB : 0 < H ^ 2 * P1 * (D * (c2 - q2)) := by positivity
              have hid0 : D * (D * (c1 - q1) * (c2 - q2) - (1 + H ^ 2) * P1 * (c2 - q2) -
                  H ^ 2 * P2 * (c1 - q1)) =
                  ((D * (c1 - q1) - P1) * (D * (c2 - q2) + P2) - H ^ 2 * P1 * P2) -
                  (1 + H ^ 2) * P2 * (D * (c1 - q1) - P1) - H ^ 2 * P1 * (D * (c2 - q2)) := by ring
              have hle0 : D * (D * (c1 - q1) * (c2 - q2) - (1 + H ^ 2) * P1 * (c2 - q2) -
                  H ^ 2 * P2 * (c1 - q1)) ≤ 0 := by linarith [hrel_hi', hid0]
              linarith [nonpos_of_mul_nonpos_right hle0 hDp]
        · rw [if_neg g2]
          by_cases g2' : c2 < q2
          · rw [if_pos g2', max_le_iff, le_min_iff, le_min_iff]
            have hB : 0 < q2 - c2 := sub_pos.mpr g2'
            have hs2' := hs2.1; dsimp only [hi] at hs2'
            rw [if_neg g2, if_pos g2', le_min_iff] at hs2'
            refine ⟨⟨by linarith, hs2'.2⟩, ⟨(max_le_iff.mp hs1').2, hdiv_step hA hB ?_⟩⟩
            rcases lt_or_gt_of_ne hD_ne with hDn | hDp
            · have : D * (c1 - q1) * (q2 - c2) < 0 :=
                mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hDn hA) hB
              linarith [show 0 < (1 + H ^ 2) * P1 * (q2 - c2) +
                (1 + H ^ 2) * P2 * (c1 - q1) by positivity]
            · by_cases hDA : D * (c1 - q1) ≤ P1
              · linarith [mul_le_mul_of_nonneg_right hDA hB.le,
                  show 0 < H ^ 2 * P1 * (q2 - c2) + (1 + H ^ 2) * P2 * (c1 - q1) by positivity]
              · by_cases hDB : D * (q2 - c2) ≤ P2
                · have := mul_le_mul_of_nonneg_left hDB hA.le
                  linarith [show 0 < (1 + H ^ 2) * P1 * (q2 - c2) + H ^ 2 * P2 * (c1 - q1) by
                    positivity]
                · have p1 : 0 < H ^ 2 * P1 * (D * (q2 - c2) - P2) :=
                    mul_pos (by positivity) (by linarith)
                  have p2 : 0 < H ^ 2 * P2 * (D * (c1 - q1)) := by positivity
                  have hid0 : D * (D * (c1 - q1) * (q2 - c2) - (1 + H ^ 2) * P1 * (q2 - c2) -
                      (1 + H ^ 2) * P2 * (c1 - q1)) =
                      (-(1 + H ^ 2) * P1 * P2 - (D * (c1 - q1) - P1) * (D * (c2 - q2) + P2)) -
                      H ^ 2 * P1 * (D * (q2 - c2) - P2) - H ^ 2 * P2 * (D * (c1 - q1)) := by ring
                  have hle0 : D * (D * (c1 - q1) * (q2 - c2) - (1 + H ^ 2) * P1 * (q2 - c2) -
                      (1 + H ^ 2) * P2 * (c1 - q1)) ≤ 0 := by linarith [hrel_lo', hid0]
                  linarith [nonpos_of_mul_nonpos_right hle0 hDp]
          · rw [if_neg g2']; exact hs1'
      · rw [if_neg g1]
        by_cases g1' : c1 < q1
        · rw [if_pos g1']
          have hA : 0 < q1 - c1 := sub_pos.mpr g1'
          have hs1' := hs1.2; dsimp only [lo] at hs1'; rw [if_neg g1, if_pos g1'] at hs1'
          by_cases g2 : q2 < c2
          · rw [if_pos g2, max_le_iff, le_min_iff, le_min_iff]
            have hB : 0 < c2 - q2 := sub_pos.mpr g2
            have hs2' := hs2.1; dsimp only [hi] at hs2'; rw [if_pos g2, le_min_iff] at hs2'
            refine ⟨⟨by linarith, hs2'.2⟩, ⟨(max_le_iff.mp hs1').2, hdiv_step hA hB ?_⟩⟩
            rcases lt_or_gt_of_ne hD_ne with hDn | hDp
            · have : D * (q1 - c1) * (c2 - q2) < 0 :=
                mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hDn hA) hB
              linarith [show 0 < H ^ 2 * P1 * (c2 - q2) + H ^ 2 * P2 * (q1 - c1) by positivity]
            · have hp1 : 0 < D * (q1 - c1) * P2 := by positivity
              have hp3 : 0 < D ^ 2 * (q1 - c1) * (c2 - q2) := by positivity
              have hid0 : P1 * (D * (c2 - q2) - H ^ 2 * P2) =
                  (-(1 + H ^ 2) * P1 * P2 - (D * (c1 - q1) - P1) * (D * (c2 - q2) + P2)) -
                  D ^ 2 * (q1 - c1) * (c2 - q2) - D * (q1 - c1) * P2 := by ring
              have hleB : D * (c2 - q2) ≤ H ^ 2 * P2 :=
                sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith [hrel_lo', hid0]) hP1)
              have hm : D * (c2 - q2) * (q1 - c1) ≤ H ^ 2 * P2 * (q1 - c1) :=
                mul_le_mul_of_nonneg_right hleB hA.le
              linarith [show 0 < H ^ 2 * P1 * (c2 - q2) by positivity,
                show D * (q1 - c1) * (c2 - q2) = D * (c2 - q2) * (q1 - c1) by ring]
          · rw [if_neg g2]
            by_cases g2' : c2 < q2
            · rw [if_pos g2', max_le_iff, le_min_iff, le_min_iff]
              have hB : 0 < q2 - c2 := sub_pos.mpr g2'
              have hs2' := hs2.1; dsimp only [hi] at hs2'
              rw [if_neg g2, if_pos g2', le_min_iff] at hs2'
              refine ⟨⟨by linarith, hs2'.2⟩, ⟨(max_le_iff.mp hs1').2, hdiv_step hA hB ?_⟩⟩
              rcases lt_or_gt_of_ne hD_ne with hDn | hDp
              · have : D * (q1 - c1) * (q2 - c2) < 0 :=
                  mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hDn hA) hB
                linarith [show 0 < H ^ 2 * P1 * (q2 - c2) +
                  (1 + H ^ 2) * P2 * (q1 - c1) by positivity]
              · by_cases hDB : D * (q2 - c2) ≤ P2
                · have := mul_le_mul_of_nonneg_left hDB hA.le
                  linarith [show 0 < H ^ 2 * P1 * (q2 - c2) + H ^ 2 * P2 * (q1 - c1) by positivity]
                · have hpB : 0 < (1 + H ^ 2) * P1 * (D * (q2 - c2) - P2) :=
                    mul_pos (by positivity) (by linarith)
                  have hpA : 0 < H ^ 2 * P2 * (D * (q1 - c1)) := by positivity
                  have hid0 : D * (D * (q1 - c1) * (q2 - c2) - H ^ 2 * P1 * (q2 - c2) -
                      (1 + H ^ 2) * P2 * (q1 - c1)) =
                      ((D * (c1 - q1) - P1) * (D * (c2 - q2) + P2) - H ^ 2 * P1 * P2) -
                      (1 + H ^ 2) * P1 * (D * (q2 - c2) - P2) - H ^ 2 * P2 * (D * (q1 - c1)) := by
                        ring
                  have hle0 : D * (D * (q1 - c1) * (q2 - c2) - H ^ 2 * P1 * (q2 - c2) -
                      (1 + H ^ 2) * P2 * (q1 - c1)) ≤ 0 := by linarith [hrel_hi', hid0]
                  linarith [nonpos_of_mul_nonpos_right hle0 hDp]
            · rw [if_neg g2']; exact hs1'
        · rw [if_neg g1']; exact hs2.1
  let Lset : Set ℝ := insert (-M)
    {y : ℝ | ∃ p ∈ G, p.1 ≠ u0 ∧ y = lo (Real.cos (u0 - p.1) / Real.sin (u0 - p.1)) p.2}
  have hLne : Lset.Nonempty := ⟨-M, mem_insert _ _⟩
  have hLub : ∀ y ∈ Lset, y ≤ M := by
    rintro y (rfl | ⟨p, hp, -, rfl⟩)
    · linarith
    · exact (hsingle _ _ (abs_le.mpr (hGsub hp).2)).2
  have hLbdd : BddAbove Lset := ⟨M, hLub⟩
  let x0 : ℝ := sSup Lset
  refine ⟨x0, ⟨le_csSup hLbdd (mem_insert _ _), csSup_le hLne hLub⟩, ?_⟩
  rintro ⟨u, c⟩ hp
  by_cases hu : u = u0
  · subst hu; rw [lorentzIP_dsNull, sub_self, Real.sin_zero]
    norm_num; positivity
  · rw [lorentzIP_dsNull_iff (hsin_ne (hGsub hp).1 hu0 hu)]
    refine hmem_back _ c x0 (le_csSup hLbdd (Or.inr ⟨(u, c), hp, hu, rfl⟩)) (csSup_le hLne ?_)
    rintro y (rfl | ⟨p1, hp1, hp1u, rfl⟩)
    · exact (hsingle _ _ (abs_le.mpr (hGsub hp).2)).1
    · exact hpair p1 hp1 (u, c) hp hp1u hu

/-- Sharp 2D de Sitter slab inequality: for every `H ≥ 0` and every measurable subset
`F ⊆ [0, 2π) × ℝ` whose cylindrical image in `dS²` satisfies `|⟨w, w'⟩_{2,1}| ≤ 1 + 2 H²`
pairwise, `volume F ≤ 4 π H` (with equality on `[0, 2π) × [-H, H]`). -/
theorem de_sitter_slab_ineq {F : Set (ℝ × ℝ)} {H : ℝ}
    (hFm : MeasurableSet F) (hFsub : F ⊆ Ico 0 (2 * π) ×ˢ univ) (hH : 0 ≤ H)
    (hlip : ∀ p ∈ F, ∀ q ∈ F, |lorentzIP (dsCyl p) (dsCyl q)| ≤ 1 + 2 * H ^ 2) :
    volume F ≤ ENNReal.ofReal (4 * π * H) := by
  suffices hcase : ∀ (H' M : ℝ) (FM : Set (ℝ × ℝ)),
      0 < H' → 0 < M → MeasurableSet FM → FM ⊆ Ico 0 (2 * π) ×ˢ Icc (-M) M →
      (∀ p ∈ FM, ∀ q ∈ FM, |lorentzIP (dsCyl p) (dsCyl q)| ≤ 1 + 2 * H' ^ 2) →
      volume FM ≤ ENNReal.ofReal (4 * π * H') by
    have hpos : ∀ H' : ℝ, 0 < H' → H ≤ H' → volume F ≤ ENNReal.ofReal (4 * π * H') := by
      intro H' hH'0 hHH'
      let Fn : ℕ → Set (ℝ × ℝ) := fun n =>
        F ∩ Ico 0 (2 * π) ×ˢ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
      have hmono : Monotone Fn := fun m n hmn p hp =>
        ⟨hp.1, hp.2.1, ⟨by linarith [hp.2.2.1, (Nat.cast_le (α := ℝ)).mpr hmn],
          by linarith [hp.2.2.2, (Nat.cast_le (α := ℝ)).mpr hmn]⟩⟩
      have hunion : (⋃ n, Fn n) = F := by
        ext p; simp only [mem_iUnion, Fn, mem_inter_iff, mem_prod, mem_Icc]
        refine ⟨fun ⟨_, h, _⟩ => h, fun hp => ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_gt |p.2|
        have := abs_le.mp hn.le
        exact ⟨n, hp, (hFsub hp).1, by linarith, by linarith⟩
      rw [← hunion, hmono.measure_iUnion]
      exact iSup_le fun n => hcase H' ((n : ℝ) + 1) (Fn n) hH'0 (by positivity)
        (hFm.inter (measurableSet_Ico.prod measurableSet_Icc)) inter_subset_right
        fun p hp q hq => (hlip p hp.1 q hq.1).trans (by nlinarith)
    rcases eq_or_lt_of_le hH with rfl | hHpos
    · have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (4 * π * ((n : ℝ) + 1)⁻¹)) atTop
          (𝓝 (ENNReal.ofReal (4 * π * 0))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h0.const_mul (4 * π))
      exact ge_of_tendsto ht (Eventually.of_forall fun n => hpos _ (by positivity) (by positivity))
    · exact hpos H hHpos le_rfl
  clear hFm hFsub hH hlip F H
  intro H M FM hH hM hFMm hFMsub hlip
  let β : ℝ → ℝ := fun c => arccot c + π / 2
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun q =>
    (if 2 * q.1 + β q.2 < 2 * π then 2 * q.1 + β q.2 else 2 * q.1 + β q.2 - 2 * π, -q.2)
  have hβ_b : ∀ c, π / 2 < β c ∧ β c < 3 * π / 2 := fun c =>
    ⟨by dsimp [β]; linarith [arccot_pos c], by dsimp [β]; linarith [arccot_lt_pi c]⟩
  have hΨ_eq : ∀ q : ℝ × ℝ, dsCyl (Ψ q) = dsNull q := by
    rintro ⟨u, c⟩
    have hcos_eq : Real.cos (Ψ (u, c)).1 = Real.cos (2 * u + β c) := by
      dsimp [Ψ]; exact if h : _ then if_pos h ▸ rfl else if_neg h ▸ Real.cos_sub_two_pi _
    have hsin_eq : Real.sin (Ψ (u, c)).1 = Real.sin (2 * u + β c) := by
      dsimp [Ψ]; exact if h : _ then if_pos h ▸ rfl else if_neg h ▸ Real.sin_sub_two_pi _
    have : √(1 + c ^ 2) ≠ 0 := by positivity
    dsimp [dsCyl, dsNull]
    rw [hcos_eq, hsin_eq, show (-c) ^ 2 = c ^ 2 by ring]
    dsimp only [β]
    rw [← add_assoc, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.sin_add, Real.cos_add, sin_arccot, cos_arccot]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> (field_simp; try ring)
  have hΨ_meas : Measurable Ψ := by
    have hlin : Measurable fun q : ℝ × ℝ => 2 * q.1 + β q.2 := by dsimp [β, arccot]; fun_prop
    exact (Measurable.ite (measurableSet_lt hlin measurable_const)
      hlin (hlin.sub measurable_const)).prodMk measurable_snd.neg
  let GM : Set (ℝ × ℝ) := (Ico 0 π ×ˢ Icc (-M) M) ∩ Ψ ⁻¹' FM
  have hGMm : MeasurableSet GM :=
    (measurableSet_Ico.prod measurableSet_Icc).inter (hFMm.preimage hΨ_meas)
  have hvol_eq : volume FM = 2 * volume GM := by
    have h1d : ∀ (c : ℝ) (S : Set ℝ), MeasurableSet S →
        volume (Ico (0 : ℝ) (2 * π) ∩ S) =
          2 * volume {u ∈ Ico (0 : ℝ) π | (Ψ (u, c)).1 ∈ S} := by
      intro c S hSm
      have ⟨hβ1, hβ2⟩ := hβ_b c
      let u1 : ℝ := (2 * π - β c) / 2
      have hu1_0 : 0 < u1 := by dsimp [u1]; linarith
      have hu1_π : u1 < π := by dsimp [u1]; linarith
      let A1 : Set ℝ := {u ∈ Ico (0 : ℝ) u1 | 2 * u + β c ∈ S}
      let A2 : Set ℝ := {u ∈ Ico u1 π | 2 * u + β c - 2 * π ∈ S}
      have hsplit_u : {u ∈ Ico (0 : ℝ) π | (Ψ (u, c)).1 ∈ S} = A1 ∪ A2 := by
        ext u; dsimp [A1, A2, Ψ]; constructor
        · rintro ⟨⟨h0, hπ⟩, hs⟩
          by_cases hlt : 2 * u + β c < 2 * π
          · rw [if_pos hlt] at hs; exact Or.inl ⟨⟨h0, by dsimp [u1]; linarith⟩, hs⟩
          · rw [if_neg hlt] at hs; exact Or.inr ⟨⟨by dsimp [u1]; linarith, hπ⟩, hs⟩
        · rintro (⟨⟨h0, h1⟩, hs⟩ | ⟨⟨h1, hπ⟩, hs⟩)
          · exact ⟨⟨h0, h1.trans hu1_π⟩, by rwa [if_pos (by dsimp [u1] at h1; linarith)]⟩
          · exact ⟨⟨hu1_0.le.trans h1, hπ⟩, by rwa [if_neg (by dsimp [u1] at h1; linarith)]⟩
      have himg1 : (fun u : ℝ => 2 * u + β c) '' A1 = Ico (β c) (2 * π) ∩ S := by
        ext φ; constructor
        · rintro ⟨u, ⟨⟨h0, h1⟩, hs⟩, rfl⟩
          exact ⟨⟨by linarith, by dsimp [u1] at h1; linarith⟩, hs⟩
        · rintro ⟨⟨h1, h2⟩, hs⟩
          refine ⟨(φ - β c) / 2, ⟨⟨by linarith, by dsimp [u1]; linarith⟩, ?_⟩, by ring⟩
          convert hs using 1; ring
      have himg2 : (fun u : ℝ => 2 * u + (β c - 2 * π)) '' A2 = Ico 0 (β c) ∩ S := by
        ext φ; constructor
        · rintro ⟨u, ⟨⟨h1, h2⟩, hs⟩, rfl⟩
          exact ⟨⟨by dsimp [u1] at h1; linarith, by linarith⟩, by convert hs using 1; ring⟩
        · rintro ⟨⟨h1, h2⟩, hs⟩
          refine ⟨(φ + 2 * π - β c) / 2, ⟨⟨by dsimp [u1]; linarith, by linarith⟩, ?_⟩, by ring⟩
          convert hs using 1; ring
      have hsplit_φ : Ico (0 : ℝ) (2 * π) ∩ S = (Ico 0 (β c) ∩ S) ∪ (Ico (β c) (2 * π) ∩ S) := by
        ext φ; constructor
        · rintro ⟨⟨h0, h2⟩, hs⟩
          rcases lt_or_ge φ (β c) with h | h
          · exact Or.inl ⟨⟨h0, h⟩, hs⟩
          · exact Or.inr ⟨⟨h, h2⟩, hs⟩
        · rintro (⟨⟨h0, h1⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩)
          · exact ⟨⟨h0, by linarith⟩, hs⟩
          · exact ⟨⟨by linarith, h2⟩, hs⟩
      have haff : ∀ (d : ℝ) (T : Set ℝ),
          volume ((fun u : ℝ => 2 * u + d) '' T) = 2 * volume T := fun d T => by
        have heq : (fun u : ℝ => 2 * u + d) '' T = (fun v : ℝ => v + d) '' ((2 : ℝ) • T) := by
          ext φ; simp only [mem_image, mem_smul_set, smul_eq_mul]
          exact ⟨fun ⟨x, hx, h⟩ => ⟨2 * x, ⟨x, hx, rfl⟩, h⟩,
            fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨x, hx, h⟩⟩
        rw [heq, image_add_right, measure_preimage_add_right, Measure.addHaar_smul]
        simp [ENNReal.ofReal_ofNat]
      have hdisj_φ : Disjoint (Ico 0 (β c) ∩ S) (Ico (β c) (2 * π) ∩ S) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h1.1.2.not_ge h2.1.1
      have hdisj_u : Disjoint A1 A2 :=
        Set.disjoint_left.mpr fun _ h1 h2 => h1.1.2.not_ge h2.1.1
      rw [hsplit_φ, measure_union hdisj_φ (measurableSet_Ico.inter hSm), ← himg1, ← himg2,
        haff, haff, hsplit_u,
        measure_union hdisj_u (measurableSet_Ico.inter (hSm.preimage (by fun_prop))),
        mul_add, add_comm]
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hFMm, Measure.prod_apply_symm hGMm,
      ← lintegral_const_mul _ (measurable_measure_prodMk_right hGMm),
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp
        (measurable_measure_prodMk_right hFMm)]
    refine lintegral_congr fun c => ?_
    by_cases hc : c ∈ Icc (-M) M
    · have hS : MeasurableSet {φ : ℝ | (φ, -c) ∈ FM} :=
        hFMm.preimage (measurable_id.prodMk measurable_const)
      have hl : (Prod.mk · (-c)) ⁻¹' FM = Ico (0 : ℝ) (2 * π) ∩ {φ | (φ, -c) ∈ FM} := by
        ext φ; exact ⟨fun h => ⟨(hFMsub h).1, h⟩, fun h => h.2⟩
      have hr : (Prod.mk · c) ⁻¹' GM =
          {u ∈ Ico (0 : ℝ) π | (Ψ (u, c)).1 ∈ {φ | (φ, -c) ∈ FM}} := by
        ext u; change (u ∈ Ico 0 π ∧ c ∈ Icc (-M) M) ∧ ((Ψ (u, c)).1, -c) ∈ FM ↔ _
        simp [hc]
      rw [hl, hr]; exact h1d c _ hS
    · have hl : (Prod.mk · (-c)) ⁻¹' FM = ∅ := by
        ext φ; simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun h => hc ⟨by linarith [(hFMsub h).2.2], by linarith [(hFMsub h).2.1]⟩
      have hr : (Prod.mk · c) ⁻¹' GM = ∅ := by
        ext u; simp only [GM, mem_preimage, mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false]
        exact fun h => hc h.1.2
      simp [hl, hr]
  -- Zorn extension of `GM` to a maximal compatible subset `Gs ⊆ [0, π) × [-M, M]`.
  let Comp : Set (Set (ℝ × ℝ)) :=
    {G | GM ⊆ G ∧ G ⊆ Ico 0 π ×ˢ Icc (-M) M ∧
      ∀ p ∈ G, ∀ q ∈ G, |lorentzIP (dsNull p) (dsNull q)| ≤ 1 + 2 * H ^ 2}
  have hGM_comp : GM ∈ Comp := ⟨Subset.rfl, inter_subset_left, fun p hp q hq => by
    rw [← hΨ_eq p, ← hΨ_eq q]; exact hlip _ hp.2 _ hq.2⟩
  have hchain : ∀ C ⊆ Comp, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ Comp, ∀ G ∈ C, G ⊆ ub := by
    clear hβ_b hΨ_eq hΨ_meas; intro C hC hch ⟨G0, hG0⟩
    refine ⟨⋃₀ C, ⟨(hC hG0).1.trans (subset_sUnion_of_mem hG0),
      sUnion_subset fun G hG => (hC hG).2.1, ?_⟩, fun G hG => subset_sUnion_of_mem hG⟩
    rintro p ⟨G1, hG1, hp1⟩ q ⟨G2, hG2, hq2⟩
    rcases hch.total hG1 hG2 with h12 | h21
    · exact (hC hG2).2.2 p (h12 hp1) q hq2
    · exact (hC hG1).2.2 p hp1 q (h21 hq2)
  obtain ⟨Gs, hGM_Gs, hGs_max⟩ := zorn_subset_nonempty Comp hchain GM hGM_comp
  obtain ⟨_, hGs_sub, hGs_rel⟩ := hGs_max.prop
  have hGs_fiber : ∀ u ∈ Ico (0 : ℝ) π, ∃ c ∈ Icc (-M) M, (u, c) ∈ Gs := by
    clear hβ_b hΨ_eq hΨ_meas hchain; intro u hu
    obtain ⟨x0, hx0, hrel0⟩ := ds_fiber_interval_nonempty hH hM hGs_sub hGs_rel u hu
    have hins : insert (u, x0) Gs ∈ Comp :=
      ⟨hGM_Gs.trans (subset_insert _ _), insert_subset ⟨hu, hx0⟩ hGs_sub, by
        rintro p (rfl | hp) q (rfl | hq)
        · rw [lorentzIP_dsNull, sub_self, Real.sin_zero]; norm_num; positivity
        · rw [show lorentzIP (dsNull (u, x0)) (dsNull q) =
            lorentzIP (dsNull q) (dsNull (u, x0)) by dsimp [lorentzIP]; ring]
          exact hrel0 q hq
        · exact hrel0 p hp
        · exact hGs_rel p hp q hq⟩
    exact ⟨x0, hx0, hGs_max.le_of_ge hins (subset_insert _ _) (mem_insert _ _)⟩
  -- Upper and lower envelopes and circle-cotangent majorants.
  let modPi : ℝ → ℝ := fun u => u - (⌊u / π⌋ : ℝ) * π
  have hmod_mem : ∀ u, modPi u ∈ Ico 0 π := fun u =>
    ⟨by have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (u / π)); dsimp [modPi]; linarith,
     by have :=
       (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (u / π)); dsimp [modPi]; linarith⟩
  have hmod_id : ∀ u ∈ Ico (0 : ℝ) π, modPi u = u := fun u hu => by
    have h0 : ⌊u / π⌋ = 0 := Int.floor_eq_iff.mpr
      ⟨by simpa using div_nonneg hu.1 Real.pi_pos.le,
        by simpa using (div_lt_one Real.pi_pos).mpr hu.2⟩
    simp [modPi, h0]
  have hmod_per : ∀ u, modPi (u + π) = modPi u := fun u => by
    dsimp [modPi]
    rw [show (u + π) / π = u / π + 1 by field_simp, Int.floor_add_one]; push_cast; ring
  have hmod_cot : ∀ u v : ℝ, 0 < v - u → v - u < π →
      Real.sin (modPi v - modPi u) ≠ 0 ∧
      Real.cos (modPi v - modPi u) / Real.sin (modPi v - modPi u) =
        Real.cos (v - u) / Real.sin (v - u) := by
    intro u v h0 hπ
    let k : ℤ := ⌊u / π⌋ - ⌊v / π⌋
    have hdiff : modPi v - modPi u = v - u + (k : ℝ) * π := by dsimp [modPi, k]; push_cast; ring
    have hsp := (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'
    have hshift : ∀ m : ℤ, Real.sin (v - u + (m : ℝ) * π) ≠ 0 ∧
        Real.cos (v - u + (m : ℝ) * π) / Real.sin (v - u + (m : ℝ) * π) =
          Real.cos (v - u) / Real.sin (v - u) := by
      intro m; induction m with
      | zero => simp [hsp]
      | succ m ih =>
        rw [show v - u + (((m : ℤ) + 1 : ℤ) : ℝ) * π =
              v - u + ((m : ℤ) : ℝ) * π + π by push_cast; ring,
          Real.sin_add_pi, Real.cos_add_pi, neg_div_neg_eq]
        exact ⟨neg_ne_zero.mpr ih.1, ih.2⟩
      | pred m ih =>
        rw [show v - u + ((-(m : ℤ) - 1 : ℤ) : ℝ) * π =
              v - u + ((-(m : ℤ) : ℤ) : ℝ) * π - π by push_cast; ring,
          Real.sin_sub_pi, Real.cos_sub_pi, neg_div_neg_eq]
        exact ⟨neg_ne_zero.mpr ih.1, ih.2⟩
    rw [hdiff]; exact hshift k
  have hsup_cot : ∀ (S : ℝ → Set ℝ), (∀ u, (S u).Nonempty) → (∀ u, S u ⊆ Icc (-M) M) →
      (∀ u v, 0 < v - u → v - u < π → ∀ c1 ∈ S u, ∀ c2 ∈ S v,
        let q := Real.cos (v - u) / Real.sin (v - u)
        (c1 - q) * (c2 + q) ≤ H ^ 2 * (1 + q ^ 2)) →
      ∀ u v, 0 < v - u → v - u < π →
        let q := Real.cos (v - u) / Real.sin (v - u)
        (sSup (S u) - q) * (sSup (S v) + q) ≤ H ^ 2 * (1 + q ^ 2) := by
    intro S hne hsub hrel u v h0 hπ q
    by_cases g1 : q < sSup (S u)
    · by_cases g2 : -q < sSup (S v)
      · let d0 : ℝ := min (sSup (S u) - q) (sSup (S v) + q)
        have hd0 : 0 < d0 := lt_min (by linarith) (by linarith)
        have heps : ∀ n : ℕ,
            (sSup (S u) - d0 / ((n : ℝ) + 2) - q) * (sSup (S v) - d0 / ((n : ℝ) + 2) + q) ≤
              H ^ 2 * (1 + q ^ 2) := fun n => by
          let ε := d0 / ((n : ℝ) + 2)
          have hε : 0 < ε := div_pos hd0 (by positivity)
          have hε_lt : ε < d0 := div_lt_self hd0 (by linarith [Nat.cast_nonneg (α := ℝ) n])
          obtain ⟨c1, hc1, hlt1⟩ := exists_lt_of_lt_csSup (hne u) (sub_lt_self _ hε)
          obtain ⟨c2, hc2, hlt2⟩ := exists_lt_of_lt_csSup (hne v) (sub_lt_self _ hε)
          exact (mul_le_mul (by linarith) (by linarith)
            (by linarith [hε_lt.trans_le (min_le_right _ _)])
            (by linarith [hε_lt.trans_le (min_le_left _ _)])).trans (hrel u v h0 hπ c1 hc1 c2 hc2)
        have h0t : Tendsto (fun n : ℕ => d0 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul d0
        simpa using le_of_tendsto
          (((tendsto_const_nhds.sub h0t).sub_const q).mul
            ((tendsto_const_nhds.sub h0t).add_const q))
          (Eventually.of_forall heps)
      · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans (by positivity)
    · by_cases g2 : sSup (S v) ≤ -q
      · obtain ⟨c1, hc1⟩ := hne u; obtain ⟨c2, hc2⟩ := hne v
        have h1 : c1 ≤ sSup (S u) := le_csSup ⟨M, fun _ h => (hsub u h).2⟩ hc1
        have h2 : c2 ≤ sSup (S v) := le_csSup ⟨M, fun _ h => (hsub v h).2⟩ hc2
        exact (show (sSup (S u) - q) * (sSup (S v) + q) ≤ (c1 - q) * (c2 + q) by nlinarith).trans
          (hrel u v h0 hπ c1 hc1 c2 hc2)
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans (by positivity)
  let Sp : ℝ → Set ℝ := fun u => {c : ℝ | (modPi u, c) ∈ Gs}
  let Sm : ℝ → Set ℝ := fun u => {d : ℝ | (modPi (-u), -d) ∈ Gs}
  have hSp_ne : ∀ u, (Sp u).Nonempty := fun u =>
    let ⟨c, _, hc⟩ := hGs_fiber _ (hmod_mem u); ⟨c, hc⟩
  have hSp_sub : ∀ u, Sp u ⊆ Icc (-M) M := fun _ _ hc => (hGs_sub hc).2
  have hSm_ne : ∀ u, (Sm u).Nonempty := fun u =>
    let ⟨c, _, hc⟩ := hGs_fiber _ (hmod_mem (-u)); ⟨-c, by simpa [Sm] using hc⟩
  have hSm_sub : ∀ u, Sm u ⊆ Icc (-M) M := fun _ _ hd =>
    ⟨by linarith [(hGs_sub hd).2.2], by linarith [(hGs_sub hd).2.1]⟩
  let cP : ℝ → ℝ := fun u => sSup (Sp u)
  let dM : ℝ → ℝ := fun u => sSup (Sm u)
  have hcP_bdd : ∀ u, |cP u| ≤ M := fun u => abs_le.mpr
    ⟨let ⟨c, hc⟩ := hSp_ne u
     (hSp_sub u hc).1.trans (le_csSup ⟨M, fun _ h => (hSp_sub u h).2⟩ hc),
     csSup_le (hSp_ne u) fun _ h => (hSp_sub u h).2⟩
  have hdM_bdd : ∀ u, |dM u| ≤ M := fun u => abs_le.mpr
    ⟨let ⟨d, hd⟩ := hSm_ne u
     (hSm_sub u hd).1.trans (le_csSup ⟨M, fun _ h => (hSm_sub u h).2⟩ hd),
     csSup_le (hSm_ne u) fun _ h => (hSm_sub u h).2⟩
  have hcP_per : ∀ u, cP (u + π) = cP u := fun u => by simp [cP, Sp, hmod_per u]
  have hdM_per : ∀ u, dM (u + π) = dM u := fun u => by
    have h1 : modPi (-(u + π)) = modPi (-u) := by
      have h := hmod_per (-(u + π)); rw [show -(u + π) + π = -u by ring] at h; exact h.symm
    dsimp only [dM, Sm]; simp_rw [h1]
  obtain ⟨ctP, hctP_ge, hctP_b, -, hctP_m, hctP_int⟩ :=
    circle_cotangent_majorant hH hM hcP_per hcP_bdd (hsup_cot Sp hSp_ne hSp_sub
      fun u v h0 hπ c1 hc1 c2 hc2 => by
        obtain ⟨hs, hq⟩ := hmod_cot u v h0 hπ
        have := ((lorentzIP_dsNull_iff hs).mp (hGs_rel _ hc1 _ hc2)).2
        change _ ≤ _ at this ⊢; rwa [hq] at this)
  obtain ⟨dtM, hdtM_ge, hdtM_b, hdtM_p, hdtM_m, hdtM_int⟩ :=
    circle_cotangent_majorant hH hM hdM_per hdM_bdd (hsup_cot Sm hSm_ne hSm_sub
      fun u v h0 hπ d1 hd1 d2 hd2 => by
        obtain ⟨hs, hq⟩ := hmod_cot (-v) (-u) (by linarith) (by linarith)
        have := ((lorentzIP_dsNull_iff hs).mp (hGs_rel _ hd2 _ hd1)).2
        change _ ≤ _ at this ⊢; rw [hq, show -u - -v = v - u by ring] at this; linarith)
  clear hmod_mem hmod_per hSp_ne hcP_bdd hcP_per hsup_cot; have hfiber_le : ∀ u ∈ Ico (0 : ℝ) π,
      volume (Prod.mk u ⁻¹' GM) ≤ ENNReal.ofReal (ctP u + dtM (-u)) := by
    intro u hu
    have hsub : Prod.mk u ⁻¹' GM ⊆ Icc (-dtM (-u)) (ctP u) := fun c hc => by
      have hGs_c : (u, c) ∈ Gs := hGM_Gs hc
      have h1 : c ≤ ctP u := (le_csSup ⟨M, fun _ h => (hSp_sub u h).2⟩
        (by change (modPi u, c) ∈ Gs; rwa [hmod_id u hu])).trans (hctP_ge u)
      have h2 : -c ≤ dtM (-u) := (le_csSup ⟨M, fun _ h => (hSm_sub (-u) h).2⟩
        (by change (modPi (- -u), - -c) ∈ Gs; rwa [neg_neg, neg_neg, hmod_id u hu])).trans
        (hdtM_ge (-u))
      exact ⟨by linarith, h1⟩
    exact (measure_mono hsub).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
  clear hSm_ne hdM_bdd; have hsum_nn : ∀ u ∈ Ico (0 : ℝ) π, 0 ≤ ctP u + dtM (-u) := fun u hu => by
    obtain ⟨c, _, hc⟩ := hGs_fiber u hu
    have h1 : c ≤ ctP u := (le_csSup ⟨M, fun _ h => (hSp_sub u h).2⟩
      (by change (modPi u, c) ∈ Gs; rwa [hmod_id u hu])).trans (hctP_ge u)
    have h2 : -c ≤ dtM (-u) := (le_csSup ⟨M, fun _ h => (hSm_sub (-u) h).2⟩
      (by change (modPi (- -u), - -c) ∈ Gs; rwa [neg_neg, neg_neg, hmod_id u hu])).trans
      (hdtM_ge (-u))
    linarith
  clear hdM_per hmod_id hSp_sub hSm_sub; have hGM_vol : volume GM ≤ ENNReal.ofReal (2 * π * H) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hGMm]
    have hset : ∫⁻ u, volume (Prod.mk u ⁻¹' GM) =
        ∫⁻ u in Ico (0 : ℝ) π, volume (Prod.mk u ⁻¹' GM) := by
      rw [← lintegral_indicator measurableSet_Ico]
      refine lintegral_congr fun u => ?_
      by_cases hu : u ∈ Ico (0 : ℝ) π
      · simp [indicator_of_mem hu]
      · have hemp : Prod.mk u ⁻¹' GM = ∅ := by
          ext c
          simp only [GM, mem_preimage, mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false]
          exact fun h => hu h.1.1
        simp [indicator_of_notMem hu, hemp]
    rw [hset]
    refine (setLIntegral_mono' measurableSet_Ico hfiber_le).trans ?_
    have hiP_iv : IntervalIntegrable ctP volume 0 π :=
      IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
        hctP_m.aestronglyMeasurable (Eventually.of_forall hctP_b)
    have hiM_iv : IntervalIntegrable (fun u => dtM (-u)) volume 0 π :=
      IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
        (hdtM_m.comp measurable_neg).aestronglyMeasurable
        (Eventually.of_forall fun u => hdtM_b (-u))
    have hiP := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hiP_iv
    have hiM := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hiM_iv
    have h1 := ofReal_integral_eq_lintegral_ofReal (hiP.add hiM) (by
      rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]
      exact ae_restrict_of_forall_mem measurableSet_Ico hsum_nn)
    simp only [Pi.add_apply] at h1
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← h1,
      ← intervalIntegral.integral_of_le Real.pi_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [intervalIntegral.integral_add hiP_iv hiM_iv]
    have hM_eq : ∫ u in (0 : ℝ)..π, dtM (-u) = ∫ u in (0 : ℝ)..π, dtM u := by
      rw [intervalIntegral.integral_comp_neg, neg_zero]
      simpa using periodic_pi_integral hdtM_p (fun a b =>
        IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
          hdtM_m.aestronglyMeasurable (Eventually.of_forall hdtM_b)) (-π)
    rw [hM_eq]; linarith
  clear hGMm hfiber_le hsum_nn; rw [hvol_eq]
  calc 2 * volume GM ≤ 2 * ENNReal.ofReal (2 * π * H) := mul_le_mul_right hGM_vol 2
    _ = ENNReal.ofReal (4 * π * H) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring


/-! ### Part V: `GL(2, ℝ)` Haar trace-fiber disintegration and main theorems -/

/-- The closed Euclidean unit disk in `ℝ²`. -/
def disk : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1}

/-- `R(K, λ)`: matrices `A` with `(1/λ) K ⊆ A(K) ⊆ λ K`. -/
def Rset (K : Set (Fin 2 → ℝ)) (lam : ℝ) : Set (Fin 2 → Fin 2 → ℝ) :=
  {A | lam⁻¹ • K ⊆ (fun x => (Matrix.of A).mulVec x) '' K ∧
    (fun x => (Matrix.of A).mulVec x) '' K ⊆ lam • K}

/-- `ρ(K, λ)`: the Haar measure `dA / |det A|²` of `R(K, λ)`. -/
noncomputable def rho (K : Set (Fin 2 → ℝ)) (lam : ℝ) : ENNReal :=
  ∫⁻ A in Rset K lam, ENNReal.ofReal (|(Matrix.of A).det| ^ 2)⁻¹

/-- Orientation-preserving part `R⁺(K, λ) = {A ∈ R(K, λ) : det A > 0}`. -/
def RsetPos (K : Set (Fin 2 → ℝ)) (lam : ℝ) : Set (Fin 2 → Fin 2 → ℝ) :=
  {A ∈ Rset K lam | 0 < (Matrix.of A).det}

/-- Orientation-reversing part `R⁻(K, λ) = {A ∈ R(K, λ) : det A < 0}`. -/
def RsetNeg (K : Set (Fin 2 → ℝ)) (lam : ℝ) : Set (Fin 2 → Fin 2 → ℝ) :=
  {A ∈ Rset K lam | (Matrix.of A).det < 0}

/-- `GL⁺(2, ℝ)` Haar measure `ρ⁺(K, λ)` of `R⁺(K, λ)`. -/
noncomputable def rhoPos (K : Set (Fin 2 → ℝ)) (lam : ℝ) : ENNReal :=
  ∫⁻ A in RsetPos K lam, ENNReal.ofReal (|(Matrix.of A).det| ^ 2)⁻¹

/-- `GL⁻(2, ℝ)` Haar measure `ρ⁻(K, λ)` of `R⁻(K, λ)`. -/
noncomputable def rhoNeg (K : Set (Fin 2 → ℝ)) (lam : ℝ) : ENNReal :=
  ∫⁻ A in RsetNeg K lam, ENNReal.ofReal (|(Matrix.of A).det| ^ 2)⁻¹

/-- Any matrix in `R(K, λ)` (with `0 ∈ interior K` and `λ > 0`) is invertible. -/
private lemma det_ne_zero_of_mem_Rset {K : Set (Fin 2 → ℝ)} {lam : ℝ}
    (h0 : (0 : Fin 2 → ℝ) ∈ interior K) (hlam : 0 < lam)
    {A : Fin 2 → Fin 2 → ℝ} (hA : A ∈ Rset K lam) : (Matrix.of A).det ≠ 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hδr : δ < r := half_lt_self hr
  have he0 : ![δ, 0] ∈ K := hball (by
    rw [mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    intro i; fin_cases i <;> simp [abs_of_pos hδ, hδr, hr])
  have he1 : ![0, δ] ∈ K := hball (by
    rw [mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    intro i; fin_cases i <;> simp [abs_of_pos hδ, hδr, hr])
  obtain ⟨u, -, hu⟩ := hA.1 ⟨![δ, 0], he0, rfl⟩
  obtain ⟨v, -, hv⟩ := hA.1 ⟨![0, δ], he1, rfl⟩
  let U : Mat2 := !![u 0, v 0; u 1, v 1]
  have hmul : Matrix.of A * U = !![lam⁻¹ * δ, 0; 0, lam⁻¹ * δ] := by
    have hu0 := congr_fun hu 0; have hu1 := congr_fun hu 1
    have hv0 := congr_fun hv 0; have hv1 := congr_fun hv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero] at hu0 hu1 hv0 hv1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, hu0, hu1, hv0, hv1]
  have hd := congr_arg Matrix.det hmul
  have hpos : 0 < lam⁻¹ * δ * (lam⁻¹ * δ) := by positivity
  intro h0d; rw [Matrix.det_mul, h0d, zero_mul, Matrix.det_fin_two_of] at hd; linarith

/-- Decomposition `ρ(K, λ) = ρ⁺(K, λ) + ρ⁻(K, λ)` on the two components of `GL(2, ℝ)`. -/
private lemma rho_eq_rhoPos_add_rhoNeg (K : Set (Fin 2 → ℝ)) (lam : ℝ) :
    rho K lam = rhoPos K lam + rhoNeg K lam := by
  let g : (Fin 2 → Fin 2 → ℝ) → ℝ≥0∞ := fun A => ENNReal.ofReal (|(Matrix.of A).det| ^ 2)⁻¹
  let Upos : Set (Fin 2 → Fin 2 → ℝ) := {A | 0 < (Matrix.of A).det}
  let Uneg : Set (Fin 2 → Fin 2 → ℝ) := {A | (Matrix.of A).det < 0}
  let Uzero : Set (Fin 2 → Fin 2 → ℝ) := {A | (Matrix.of A).det = 0}
  have hdet_c : Continuous fun A : Fin 2 → Fin 2 → ℝ => (Matrix.of A).det := by
    simp only [Matrix.det_fin_two, Matrix.of_apply]; fun_prop
  have hm_pos : MeasurableSet Upos := (isOpen_lt continuous_const hdet_c).measurableSet
  have hm_neg : MeasurableSet Uneg := (isOpen_lt hdet_c continuous_const).measurableSet
  have hm_zero : MeasurableSet Uzero := (isClosed_eq hdet_c continuous_const).measurableSet
  have hdisj1 : Disjoint Upos Uneg := Set.disjoint_left.mpr fun A h1 h2 =>
    (lt_trans (show 0 < (Matrix.of A).det from h1) (show (Matrix.of A).det < 0 from h2)).false
  have hdisj2 : Disjoint (Upos ∪ Uneg) Uzero := Set.disjoint_left.mpr fun _ h1 h2 => by
    exact h1.elim (fun h => h.ne' h2) (fun h => h.ne h2)
  have huniv : (Upos ∪ Uneg) ∪ Uzero = univ := by
    ext A; simp only [mem_union, mem_univ, iff_true, Upos, Uneg, Uzero]
    rcases lt_trichotomy (Matrix.of A).det 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  let μ := volume.restrict (Rset K lam)
  have hzero : ∫⁻ A in Uzero, g A ∂μ = 0 :=
    (lintegral_eq_zero_iff
      (ENNReal.measurable_ofReal.comp ((hdet_c.abs.pow 2).measurable.inv))).mpr
      (ae_restrict_of_forall_mem hm_zero fun A (hA : (Matrix.of A).det = 0) => by simp [hA])
  have htot : ∫⁻ A, g A ∂μ = (∫⁻ A in Upos, g A ∂μ) + ∫⁻ A in Uneg, g A ∂μ := by
    rw [← setLIntegral_univ, ← huniv, lintegral_union hm_zero hdisj2, hzero, add_zero,
      lintegral_union hm_neg hdisj1]
  have hrp : μ.restrict Upos = volume.restrict (RsetPos K lam) := by
    rw [Measure.restrict_restrict hm_pos, inter_comm]; rfl
  have hrn : μ.restrict Uneg = volume.restrict (RsetNeg K lam) := by
    rw [Measure.restrict_restrict hm_neg, inter_comm]; rfl
  simpa only [rho, rhoPos, rhoNeg, μ, g, hrp, hrn] using htot

private lemma mul_adj2 (M : Mat2) : M * adj2 M = M.det • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [adj2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]; ring)

private lemma adj2_mul (M : Mat2) : adj2 M * M = M.det • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [adj2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]; ring)

private lemma abs_eq_one_of_sq {x : ℝ} (hx : x ^ 2 = 1) : |x| = 1 :=
  (sq_eq_one_iff.mp (by rw [sq_abs]; exact hx)).resolve_right (by linarith [abs_nonneg x])

/-- Origin-symmetrization `K ∩ (-K)` only enlarges `R(K, λ)`. -/
private lemma rset_subset_symm {K : Set (Fin 2 → ℝ)} {lam : ℝ}
    (h0 : (0 : Fin 2 → ℝ) ∈ interior K) (hlam : 0 < lam) :
    Rset K lam ⊆ Rset (K ∩ -K) lam := by
  intro A hA
  have hdet := det_ne_zero_of_mem_Rset h0 hlam hA
  have hinj : Function.Injective (Matrix.of A).mulVec := fun u v huv => by
    have h1 := congr_arg (adj2 (Matrix.of A)).mulVec huv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, adj2_mul] at h1
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    ext i; exact mul_left_cancel₀ hdet (congr_fun h1 i)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    obtain ⟨u, huK, hu⟩ := hA.1 ⟨z, hz1, rfl⟩
    obtain ⟨v, hvK, hv⟩ := hA.1 ⟨-z, hz2, rfl⟩
    dsimp only at hu hv
    have hvu : v = -u := hinj (by rw [hv, Matrix.mulVec_neg, hu, smul_neg])
    exact ⟨u, ⟨huK, by simpa [hvu] using hvK⟩, hu⟩
  · rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    obtain ⟨u, huK, hu⟩ := hA.2 ⟨x, hx1, rfl⟩
    obtain ⟨v, hvK, hv⟩ := hA.2 ⟨-x, hx2, rfl⟩
    dsimp only at hu hv
    have hvu : u = -v := by
      have : lam • u = -(lam • v) := by rw [hu, hv, Matrix.mulVec_neg, neg_neg]
      ext i; have hi := congr_fun this i
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ hlam.ne' (by simp only [Pi.neg_apply]; linarith)
    exact ⟨u, ⟨huK, by simpa [hvu] using hvK⟩, hu⟩

/-- Four-dimensional coordinate space `(ℝ × ℝ) × (ℝ × ℝ)` for `2 × 2` real matrices. -/
private abbrev R4 := (ℝ × ℝ) × (ℝ × ℝ)

private def toMat4 (p : R4) : Mat2 := !![p.1.1, p.1.2; p.2.1, p.2.2]

private def mat4Equiv : (Fin 2 → Fin 2 → ℝ) ≃ᵐ R4 :=
  MeasurableEquiv.finTwoArrow.trans
    (MeasurableEquiv.finTwoArrow.prodCongr MeasurableEquiv.finTwoArrow)

private lemma toMat4_mat4Equiv (A : Fin 2 → Fin 2 → ℝ) :
    toMat4 (mat4Equiv A) = Matrix.of A := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat4Equiv_symm_toMat4 (p : R4) :
    Matrix.of (mat4Equiv.symm p) = toMat4 p := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma volume_preserving_mat4Equiv :
    MeasurePreserving mat4Equiv volume volume := by
  rw [Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ)]
  exact ((volume_preserving_finTwoArrow ℝ).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_finTwoArrow (Fin 2 → ℝ))

private lemma volume_r4_isAddHaar : (volume : Measure R4).IsAddHaarMeasure := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [Measure.volume_eq_prod]; infer_instance

private def r4ToFin4 : R4 ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  invFun v := ((v 0, v 1), (v 2, v 3))
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl

/-- Explicit `4 × 4` determinant of a continuous linear endomorphism of `R4`. -/
private def basisR4 : Fin 4 → R4
  | 0 => ((1, 0), (0, 0))
  | 1 => ((0, 1), (0, 0))
  | 2 => ((0, 0), (1, 0))
  | 3 => ((0, 0), (0, 1))

private lemma det_clm_r4 (L : R4 →L[ℝ] R4) :
    L.det = (Matrix.of fun i j : Fin 4 =>
      ![(L (basisR4 j)).1.1, (L (basisR4 j)).1.2,
        (L (basisR4 j)).2.1, (L (basisR4 j)).2.2] i).det := by
  let b : Module.Basis (Fin 4) ℝ R4 := (Pi.basisFun ℝ (Fin 4)).map r4ToFin4.symm
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix b L.toLinearMap]
  have hmat : LinearMap.toMatrix b b L.toLinearMap =
      Matrix.of fun i j : Fin 4 =>
        ![(L (basisR4 j)).1.1, (L (basisR4 j)).1.2,
          (L (basisR4 j)).2.1, (L (basisR4 j)).2.2] i := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [b, LinearMap.toMatrix_apply, Pi.basisFun_apply]; rfl)
  rw [hmat]

/-- Explicit expansion of a `4 × 4` matrix determinant over `ℝ`. -/
private lemma det_fin4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_castSucc, Fin.isValue]
  have h3 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have hc2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  simp only [h3, hc2]; norm_num; ring

private def pr00 : R4 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
  (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
private def pr01 : R4 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
  (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
private def pr10 : R4 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
private def pr11 : R4 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))

private def mkCLM4 (f00 f01 f10 f11 : R4 →L[ℝ] ℝ) : R4 →L[ℝ] R4 :=
  (f00.prod f01).prod (f10.prod f11)

private lemma hasFDerivAt_r4 {Φ : R4 → R4} {f00 f01 f10 f11 : R4 →L[ℝ] ℝ} {p : R4}
    (h00 : HasFDerivAt (fun q => (Φ q).1.1) f00 p)
    (h01 : HasFDerivAt (fun q => (Φ q).1.2) f01 p)
    (h10 : HasFDerivAt (fun q => (Φ q).2.1) f10 p)
    (h11 : HasFDerivAt (fun q => (Φ q).2.2) f11 p) :
    HasFDerivAt Φ (mkCLM4 f00 f01 f10 f11) p :=
  (h00.prodMk h01).prodMk (h10.prodMk h11)

/-- Conjugation `A ↦ S * A * S⁻¹` preserves `4D` Lebesgue measure on `2 × 2` matrices. -/
private lemma conj_setLIntegral_eq {S : Mat2} (hS : S.det ≠ 0)
    (E : Set (Fin 2 → Fin 2 → ℝ)) (g : (Fin 2 → Fin 2 → ℝ) → ℝ≥0∞) :
    let Sinv : Mat2 := S.det⁻¹ • adj2 S
    let conj : (Fin 2 → Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) :=
      fun A i j => (S * Matrix.of A * Sinv) i j
    ∫⁻ A in conj '' E, g A = ∫⁻ A in E, g (conj A) := by
  intro Sinv conj
  have hSS : S * Sinv = 1 := by
    dsimp [Sinv]; rw [Matrix.mul_smul, mul_adj2, smul_smul, inv_mul_cancel₀ hS, one_smul]
  have hS'S : Sinv * S = 1 := by
    dsimp [Sinv]; rw [Matrix.smul_mul, adj2_mul, smul_smul, inv_mul_cancel₀ hS, one_smul]
  have hdet_prod : S.det * Sinv.det = 1 := by rw [← Matrix.det_mul, hSS, Matrix.det_one]
  let mkConj : Mat2 → Mat2 → R4 →L[ℝ] R4 := fun P Q =>
    let row : Fin 2 → Fin 2 → R4 →L[ℝ] ℝ := fun i j =>
      (P i 0 * Q 0 j) • pr00 + (P i 0 * Q 1 j) • pr01 +
      (P i 1 * Q 0 j) • pr10 + (P i 1 * Q 1 j) • pr11
    mkCLM4 (row 0 0) (row 0 1) (row 1 0) (row 1 1)
  have htoMat_conj : ∀ P Q (p : R4), toMat4 (mkConj P Q p) = P * toMat4 p * Q := by
    intro P Q p; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [toMat4, mkConj, mkCLM4, pr00, pr01, pr10, pr11, Matrix.mul_apply, Fin.sum_univ_two];
       ring)
  let L : R4 →L[ℝ] R4 := mkConj S Sinv
  let Linv : R4 →L[ℝ] R4 := mkConj Sinv S
  have hleft : Function.LeftInverse Linv L := fun p => by
    have h := htoMat_conj Sinv S (L p)
    rw [htoMat_conj S Sinv p, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS'S, Matrix.one_mul,
      Matrix.mul_assoc, hS'S, Matrix.mul_one] at h
    rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    have h00 := congr_fun (congr_fun h 0) 0; have h01 := congr_fun (congr_fun h 0) 1
    have h10 := congr_fun (congr_fun h 1) 0; have h11 := congr_fun (congr_fun h 1) 1
    simp only [toMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h00 h01 h10 h11
    exact Prod.ext (Prod.ext h00 h01) (Prod.ext h10 h11)
  have hright : Function.RightInverse Linv L := fun p => by
    have h := htoMat_conj S Sinv (Linv p)
    rw [htoMat_conj Sinv S p, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSS, Matrix.one_mul,
      Matrix.mul_assoc, hSS, Matrix.mul_one] at h
    rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    have h00 := congr_fun (congr_fun h 0) 0; have h01 := congr_fun (congr_fun h 0) 1
    have h10 := congr_fun (congr_fun h 1) 0; have h11 := congr_fun (congr_fun h 1) 1
    simp only [toMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h00 h01 h10 h11
    exact Prod.ext (Prod.ext h00 h01) (Prod.ext h10 h11)
  have hLdet : L.det = 1 := by
    have hfac : L.det = (S.det * Sinv.det) ^ 2 := by
      rw [det_clm_r4 L, det_fin4, Matrix.det_fin_two, Matrix.det_fin_two]
      have hv2 : ∀ a b c d : ℝ, ![a, b, c, d] 2 = c := fun _ _ _ _ => rfl
      have hv3 : ∀ a b c d : ℝ, ![a, b, c, d] 3 = d := fun _ _ _ _ => rfl
      simp only [L, mkConj, mkCLM4, basisR4, pr00, pr01, pr10, pr11, Matrix.of_apply,
        ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hv2, hv3, Fin.isValue]
      ring
    rw [hfac, hdet_prod, one_pow]
  let eL : R4 ≃ᵐ R4 :=
    { toFun := L, invFun := Linv, left_inv := hleft, right_inv := hright,
      measurable_toFun := L.continuous.measurable,
      measurable_invFun := Linv.continuous.measurable }
  have hmpL : MeasurePreserving eL volume volume :=
    ⟨eL.measurable, Measure.ext fun s hs => by
      rw [Measure.map_apply eL.measurable hs]
      change volume (L.toLinearMap ⁻¹' s) = volume s
      have := volume_r4_isAddHaar
      have hLd : LinearMap.det L.toLinearMap = 1 := hLdet
      rw [Measure.addHaar_preimage_linearMap volume (f := L.toLinearMap) (by rw [hLd]; norm_num),
        hLd]; simp⟩
  let eC : (Fin 2 → Fin 2 → ℝ) ≃ᵐ (Fin 2 → Fin 2 → ℝ) :=
    (mat4Equiv.trans eL).trans mat4Equiv.symm
  have hmpC : MeasurePreserving eC volume volume :=
    (volume_preserving_mat4Equiv.symm.comp hmpL).comp volume_preserving_mat4Equiv
  have heC : (eC : (Fin 2 → Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ)) = conj := by
    ext A i j
    change (mat4Equiv.symm (L (mat4Equiv A))) i j = (S * Matrix.of A * Sinv) i j
    have h := congr_fun (congr_fun (mat4Equiv_symm_toMat4 (L (mat4Equiv A))) i) j
    rw [htoMat_conj, toMat4_mat4Equiv] at h; exact h
  have := hmpC.setLIntegral_comp_emb eC.measurableEmbedding g E
  simpa only [heC] using this.symm

private lemma rset_linear_image {S : Mat2} (hS : S.det ≠ 0)
    (K : Set (Fin 2 → ℝ)) (lam : ℝ) :
    let Sinv : Mat2 := S.det⁻¹ • adj2 S
    let conj : (Fin 2 → Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) :=
      fun A i j => (S * Matrix.of A * Sinv) i j
    Rset (S.mulVec '' K) lam = conj '' Rset K lam ∧
    (∀ A, (Matrix.of (conj A)).det = (Matrix.of A).det) := by
  intro Sinv conj
  have hSS : S * Sinv = 1 := by
    dsimp [Sinv]; rw [Matrix.mul_smul, mul_adj2, smul_smul, inv_mul_cancel₀ hS, one_smul]
  have hS'S : Sinv * S = 1 := by
    dsimp [Sinv]; rw [Matrix.smul_mul, adj2_mul, smul_smul, inv_mul_cancel₀ hS, one_smul]
  have hdet_c : ∀ A, (Matrix.of (conj A)).det = (Matrix.of A).det := fun A => by
    have : Matrix.of (conj A) = S * Matrix.of A * Sinv := by ext i j; rfl
    rw [this, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hSS,
      Matrix.det_one, one_mul]
  have hmem : ∀ (P Q : Mat2), P * Q = 1 → Q * P = 1 → ∀ (E : Set (Fin 2 → ℝ)) (A : Mat2),
      (fun i j => A i j) ∈ Rset E lam →
      (fun i j => (P * A * Q) i j) ∈ Rset (P.mulVec '' E) lam := by
    intro P Q _ hQP E A ⟨h1, h2⟩
    have hof : Matrix.of (fun i j => (P * A * Q) i j) = P * A * Q := by ext i j; rfl
    have hAof : Matrix.of (fun i j => A i j) = A := by ext i j; rfl
    refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      dsimp only; rw [← Matrix.mulVec_smul]
      obtain ⟨u, hu, hAu⟩ := h1 ⟨x, hx, rfl⟩
      dsimp only at hAu ⊢; rw [hAof] at hAu
      refine ⟨P.mulVec u, ⟨u, hu, rfl⟩, ?_⟩
      dsimp only; rw [hof, Matrix.mulVec_mulVec, Matrix.mul_assoc, hQP, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hAu]
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      dsimp only
      rw [hof, Matrix.mulVec_mulVec, Matrix.mul_assoc, hQP, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
      obtain ⟨u, hu, hAu⟩ := h2 ⟨x, hx, rfl⟩
      dsimp only at hAu; rw [hAof] at hAu
      exact ⟨P.mulVec u, ⟨u, hu, rfl⟩, by dsimp only; rw [← Matrix.mulVec_smul, hAu]⟩
  refine ⟨Set.ext fun B => ⟨fun hB => ?_, ?_⟩, hdet_c⟩
  · refine ⟨fun i j => (Sinv * Matrix.of B * S) i j, ?_, ?_⟩
    · have himg : Sinv.mulVec '' (S.mulVec '' K) = K := by
        ext x; simp only [mem_image]; constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [Matrix.mulVec_mulVec, hS'S, Matrix.one_mulVec]
        · intro hx
          exact ⟨S.mulVec x, ⟨x, hx, rfl⟩, by rw [Matrix.mulVec_mulVec, hS'S, Matrix.one_mulVec]⟩
      simpa only [himg] using hmem Sinv S hS'S hSS (S.mulVec '' K) (Matrix.of B) hB
    · ext i j
      change (S * (Sinv * Matrix.of B * S) * Sinv) i j = B i j
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSS, Matrix.one_mul, Matrix.mul_assoc, hSS,
        Matrix.mul_one]; rfl
  · rintro ⟨A, hA, rfl⟩
    exact hmem S Sinv hSS hS'S K (Matrix.of A) hA

/-- `GL(2, ℝ)` invariance of `ρ⁺`: `ρ⁺(S(K), λ) = ρ⁺(K, λ)` for every `S ∈ GL(2, ℝ)`. -/
theorem rhoPos_linear_image (K : Set (Fin 2 → ℝ)) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : S.det ≠ 0) (lam : ℝ) :
    rhoPos (S.mulVec '' K) lam = rhoPos K lam := by
  obtain ⟨hR, hdet⟩ := rset_linear_image hS K lam
  let conj : (Fin 2 → Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) :=
    fun A i j => (S * Matrix.of A * (S.det⁻¹ • adj2 S)) i j
  have hRp : RsetPos (S.mulVec '' K) lam = conj '' RsetPos K lam := by
    ext B; simp only [RsetPos, hR, mem_image, conj]
    exact ⟨fun ⟨⟨A, hA, hAB⟩, hd⟩ => ⟨A, ⟨hA, by rwa [← hAB, hdet A] at hd⟩, hAB⟩,
      fun ⟨A, ⟨hA, hd⟩, hAB⟩ => ⟨⟨A, hA, hAB⟩, by rwa [← hAB, hdet A]⟩⟩
  simp only [rhoPos, hRp, conj_setLIntegral_eq hS, conj, hdet]

/-- `GL(2, ℝ)` invariance of `ρ⁻`: `ρ⁻(S(K), λ) = ρ⁻(K, λ)` for every `S ∈ GL(2, ℝ)`. -/
theorem rhoNeg_linear_image (K : Set (Fin 2 → ℝ)) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : S.det ≠ 0) (lam : ℝ) :
    rhoNeg (S.mulVec '' K) lam = rhoNeg K lam := by
  obtain ⟨hR, hdet⟩ := rset_linear_image hS K lam
  let conj : (Fin 2 → Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) :=
    fun A i j => (S * Matrix.of A * (S.det⁻¹ • adj2 S)) i j
  have hRn : RsetNeg (S.mulVec '' K) lam = conj '' RsetNeg K lam := by
    ext B; simp only [RsetNeg, hR, mem_image, conj]
    exact ⟨fun ⟨⟨A, hA, hAB⟩, hd⟩ => ⟨A, ⟨hA, by rwa [← hAB, hdet A] at hd⟩, hAB⟩,
      fun ⟨A, ⟨hA, hd⟩, hAB⟩ => ⟨⟨A, hA, hAB⟩, by rwa [← hAB, hdet A]⟩⟩
  simp only [rhoNeg, hRn, conj_setLIntegral_eq hS, conj, hdet]

/-- `GL(2, ℝ)` invariance of `ρ`: `ρ(S(K), λ) = ρ(K, λ)` for every `S ∈ GL(2, ℝ)`. -/
theorem rho_linear_image (K : Set (Fin 2 → ℝ)) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : S.det ≠ 0) (lam : ℝ) :
    rho (S.mulVec '' K) lam = rho K lam := by
  rw [rho_eq_rhoPos_add_rhoNeg, rho_eq_rhoPos_add_rhoNeg,
    rhoPos_linear_image K S hS lam, rhoNeg_linear_image K S hS lam]

/-- Explicit inverse `ε • adj2 B` for `B ∈ SL±(2, ℝ)` with `det B = ε ∈ {1, -1}`. -/
private def invSL (ε : ℝ) (B : Mat2) : Mat2 := ε • adj2 B

private lemma mul_invSL {ε : ℝ} {B : Mat2} (hε : ε ^ 2 = 1) (hB : B.det = ε) :
    B * invSL ε B = 1 := by
  dsimp [invSL]; rw [Matrix.mul_smul, mul_adj2, hB, smul_smul, ← sq, hε, one_smul]

private lemma invSL_mul {ε : ℝ} {B : Mat2} (hε : ε ^ 2 = 1) (hB : B.det = ε) :
    invSL ε B * B = 1 := by
  dsimp [invSL]; rw [Matrix.smul_mul, adj2_mul, hB, smul_smul, ← sq, hε, one_smul]

private lemma det_invSL {ε : ℝ} {B : Mat2} (hε : ε ^ 2 = 1) (hB : B.det = ε) :
    (invSL ε B).det = ε := by
  have h := congr_arg Matrix.det (mul_invSL hε hB)
  rw [Matrix.det_mul, hB, Matrix.det_one] at h
  linear_combination ε * h - (invSL ε B).det * hε

/-- Origin-symmetric compact convex body in `ℝ²` containing the origin in its interior. -/
private def IsSymmBody (K : Set (Fin 2 → ℝ)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (0 : Fin 2 → ℝ) ∈ interior K ∧ ∀ x ∈ K, -x ∈ K

private lemma isSymmBody_disk : IsSymmBody disk := by
  refine ⟨?_, ?_, ?_, fun x (hx : x 0 ^ 2 + x 1 ^ 2 ≤ 1) => by simpa [disk] using hx⟩
  · intro x hx y hy a b ha hb hab
    change (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 ≤ 1
    have hx' : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hx
    have hy' : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := hy
    have hdiff : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 =
        (a + b) * (a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2)) -
        a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
    have hnn : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by positivity
    rw [hdiff, hab, one_mul]; nlinarith
  · refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
    refine isBounded_iff_forall_norm_le.mpr ⟨1, fun x (hx : x 0 ^ 2 + x 1 ^ 2 ≤ 1) => ?_⟩
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have h0 : |x 0| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1)],
      by nlinarith [sq_nonneg (x 1)]⟩
    have h1 : |x 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x 0)],
      by nlinarith [sq_nonneg (x 0)]⟩
    fin_cases i <;> simpa [Real.norm_eq_abs]
  · refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1 / 2, by norm_num, ?_⟩)
    intro x hx
    rw [mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)] at hx
    have h0 := abs_lt.mp (hx 0); have h1 := abs_lt.mp (hx 1)
    change x 0 ^ 2 + x 1 ^ 2 ≤ 1; nlinarith

/-- Minkowski operator norm `opNorm K B = sup_{x ∈ K} gauge K (B x)`. -/
private noncomputable def opNorm (K : Set (Fin 2 → ℝ)) (B : Mat2) : ℝ :=
  sSup ((fun x => gauge K (B.mulVec x)) '' K)

private lemma gauge_props {K : Set (Fin 2 → ℝ)} (hK : IsSymmBody K) :
    (∀ x, 0 ≤ gauge K x) ∧
    (∀ (c : ℝ) x, gauge K (c • x) = |c| * gauge K x) ∧
    (∀ x y, gauge K (x + y) ≤ gauge K x + gauge K y) ∧
    (∀ x, x ∈ K ↔ gauge K x ≤ 1) ∧
    (∀ x, gauge K x = 0 ↔ x = 0) ∧
    (∃ c2 > 0, ∀ x, gauge K x ≤ c2 * ‖x‖) ∧
    Continuous (gauge K) := by
  rcases hK with ⟨hconv, hcomp, h0int, hsymm⟩
  have h0K : (0 : Fin 2 → ℝ) ∈ K := interior_subset h0int
  have hneg : ∀ x, gauge K (-x) = gauge K x := fun x => by
    simp only [gauge_def]; congr 1; ext r; refine and_congr_right fun _ => ?_
    exact ⟨fun ⟨y, hy, hyx⟩ =>
        ⟨-y, hsymm y hy, by dsimp only at hyx ⊢; rw [smul_neg, hyx, neg_neg]⟩,
      fun ⟨y, hy, hyx⟩ => ⟨-y, hsymm y hy, by dsimp only at hyx ⊢; rw [smul_neg, hyx]⟩⟩
  have hsmul : ∀ (c : ℝ) x, gauge K (c • x) = |c| * gauge K x := fun c x => by
    rcases le_or_gt 0 c with hc | hc
    · rw [abs_of_nonneg hc]; exact gauge_smul_of_nonneg hc x
    · rw [abs_of_neg hc, show c • x = -((-c) • x) by rw [neg_smul, neg_neg], hneg]
      exact gauge_smul_of_nonneg (by linarith) x
  have hadd : ∀ x y, gauge K (x + y) ≤ gauge K x + gauge K y :=
    gauge_add_le hconv (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0int))
  obtain ⟨r1, hr1, hball1⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0int)
  obtain ⟨R2, hR2_bdd⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  let r2 : ℝ := max R2 1
  have hr2 : 0 < r2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hupper : ∀ x, gauge K x ≤ (2 / r1) * ‖x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hpos : 0 < 2 / r1 * ‖x‖ := by positivity
      refine gauge_le_of_mem hpos.le ⟨(2 / r1 * ‖x‖)⁻¹ • x, hball1 ?_,
        smul_inv_smul₀ hpos.ne' x⟩
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
        show (2 / r1 * ‖x‖)⁻¹ * ‖x‖ = r1 / 2 by field_simp]; linarith
  have hlower : ∀ x, r2⁻¹ * ‖x‖ ≤ gauge K x := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hpos : 0 < 2 / r1 * ‖x‖ := by positivity
      rw [gauge_def]
      refine le_csInf
        ⟨2 / r1 * ‖x‖, hpos, (2 / r1 * ‖x‖)⁻¹ • x, hball1 (by
          rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
            show (2 / r1 * ‖x‖)⁻¹ * ‖x‖ = r1 / 2 by field_simp]; linarith),
         smul_inv_smul₀ hpos.ne' x⟩ ?_
      rintro r ⟨hr, y, hy, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have hyr : ‖y‖ ≤ r2 := (hR2_bdd y hy).trans (le_max_left _ _)
      calc r2⁻¹ * (r * ‖y‖) = r * (r2⁻¹ * ‖y‖) := by ring
        _ ≤ r * (r2⁻¹ * r2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hyr (inv_nonneg.mpr hr2.le)) hr.le
        _ = r := by rw [inv_mul_cancel₀ hr2.ne', mul_one]
  have hmem : ∀ x, x ∈ K ↔ gauge K x ≤ 1 := fun x => by
    refine ⟨fun hx => gauge_le_of_mem zero_le_one (by simpa using hx), fun hle => ?_⟩
    have hseq : ∀ n : ℕ, (1 + ((n : ℝ) + 1)⁻¹)⁻¹ • x ∈ K := fun n => by
      have hlt : gauge K x < 1 + ((n : ℝ) + 1)⁻¹ :=
        lt_of_le_of_lt hle (lt_add_of_pos_right 1 (by positivity))
      rw [gauge_def] at hlt
      have hp : 0 < 2 / r1 * ‖x‖ + 1 := by positivity
      have hne_s : ({r : ℝ | 0 < r ∧ x ∈ r • K}).Nonempty :=
        ⟨2 / r1 * ‖x‖ + 1, hp, (2 / r1 * ‖x‖ + 1)⁻¹ • x, hball1 (by
          rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp]
          have : (2 / r1 * ‖x‖ + 1)⁻¹ * ‖x‖ < r1 / 2 := by
            rw [inv_mul_lt_iff₀ hp]; field_simp; linarith
          exact this.trans (half_lt_self hr1)), smul_inv_smul₀ hp.ne' x⟩
      obtain ⟨r, ⟨hr, y, hy, rfl⟩, hrl⟩ := exists_lt_of_csInf_lt hne_s hlt
      have hden : 0 < 1 + ((n : ℝ) + 1)⁻¹ := by positivity
      have ht : 0 ≤ (1 + ((n : ℝ) + 1)⁻¹)⁻¹ * r := mul_nonneg (inv_nonneg.mpr hden.le) hr.le
      have ht1 : (1 + ((n : ℝ) + 1)⁻¹)⁻¹ * r ≤ 1 :=
        (inv_mul_le_iff₀ hden).mpr (by linarith)
      simpa [smul_smul] using hconv hy h0K ht (sub_nonneg.mpr ht1) (add_sub_cancel _ _)
    have htend : Tendsto (fun n : ℕ => (1 + ((n : ℝ) + 1)⁻¹)⁻¹ • x) atTop (𝓝 x) := by
      have h1 : Tendsto (fun n : ℕ => (1 + ((n : ℝ) + 1)⁻¹)⁻¹) atTop (𝓝 ((1 + 0)⁻¹)) :=
        ((tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))).inv₀ (by norm_num)
      simpa using h1.smul_const x
    exact hcomp.isClosed.mem_of_tendsto htend (Eventually.of_forall hseq)
  have hzero : ∀ x, gauge K x = 0 ↔ x = 0 := fun x =>
    ⟨fun h => norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right ((hlower x).trans_eq h) (inv_pos.mpr hr2)),
     fun h => by simp [h]⟩
  have hcont : Continuous (gauge K) := by
    refine Metric.continuous_iff.mpr fun x ε hε =>
      ⟨ε / (2 / r1), div_pos hε (by positivity), fun y hy => ?_⟩
    rw [Real.dist_eq]
    have h1 : gauge K y - gauge K x ≤ gauge K (y - x) := by
      have := hadd (y - x) x; rw [sub_add_cancel] at this; linarith
    have h2 : gauge K x - gauge K y ≤ gauge K (y - x) := by
      have := hadd (x - y) y; rw [sub_add_cancel, show x - y = -(y - x) by abel, hneg] at this
      linarith
    have h3 : gauge K (y - x) < ε := lt_of_le_of_lt (hupper (y - x)) (by
      rw [dist_eq_norm] at hy
      calc 2 / r1 * ‖y - x‖ < 2 / r1 * (ε / (2 / r1)) :=
            mul_lt_mul_of_pos_left hy (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity))
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact ⟨fun _ => gauge_nonneg _, hsmul, hadd, hmem, hzero, ⟨2 / r1, by positivity, hupper⟩, hcont⟩

private lemma opNorm_props {K : Set (Fin 2 → ℝ)} (hK : IsSymmBody K) :
    (∀ B, 0 ≤ opNorm K B) ∧
    (∀ B, B ≠ 0 → 0 < opNorm K B) ∧
    (∀ B x, gauge K (B.mulVec x) ≤ opNorm K B * gauge K x) ∧
    (∀ B M, 0 ≤ M → (∀ x ∈ K, gauge K (B.mulVec x) ≤ M) → opNorm K B ≤ M) ∧
    (∀ (c : ℝ) B, opNorm K (c • B) = |c| * opNorm K B) ∧
    (∀ B1 B2, opNorm K (B1 * B2) ≤ opNorm K B1 * opNorm K B2) ∧
    opNorm K 1 = 1 ∧
    Continuous (fun p : R4 => opNorm K (toMat4 p)) := by
  obtain ⟨hnn, hsmul, hadd, hmem, hzero, ⟨c2, hc2, hupper⟩, hcont⟩ := gauge_props hK
  have h0K : (0 : Fin 2 → ℝ) ∈ K := interior_subset hK.2.2.1
  have hKne : K.Nonempty := ⟨0, h0K⟩
  have himg_bdd : ∀ B : Mat2, BddAbove ((fun x => gauge K (B.mulVec x)) '' K) := fun B =>
    (hK.2.1.image (hcont.comp (continuous_pi fun i => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fun_prop))).bddAbove
  have hle_mem : ∀ B, ∀ x ∈ K, gauge K (B.mulVec x) ≤ opNorm K B := fun B x hx =>
    le_csSup (himg_bdd B) ⟨x, hx, rfl⟩
  have hop_nn : ∀ B, 0 ≤ opNorm K B := fun B => (hnn _).trans (hle_mem B 0 h0K)
  have hop_le : ∀ B M, 0 ≤ M → (∀ x ∈ K, gauge K (B.mulVec x) ≤ M) → opNorm K B ≤ M :=
    fun B M _ h => csSup_le (hKne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  have hop_bound : ∀ B x, gauge K (B.mulVec x) ≤ opNorm K B * gauge K x := fun B x => by
    by_cases hx : x = 0
    · simp [hx]
    · have hgx : 0 < gauge K x := lt_of_le_of_ne (hnn x) (Ne.symm ((hzero x).not.mpr hx))
      have hxk : (gauge K x)⁻¹ • x ∈ K := (hmem _).mpr (by
        rw [hsmul, abs_of_pos (inv_pos.mpr hgx), inv_mul_cancel₀ hgx.ne'])
      have h1 := hle_mem B _ hxk
      rw [Matrix.mulVec_smul, hsmul, abs_of_pos (inv_pos.mpr hgx)] at h1
      linarith [(inv_mul_le_iff₀ hgx).mp h1]
  have hop_pos : ∀ B : Mat2, B ≠ 0 → 0 < opNorm K B := fun B hB => by
    have hex : ∃ v : Fin 2 → ℝ, B.mulVec v ≠ 0 := by
      by_contra h; have hall := fun v => not_not.mp (not_exists.mp h v); apply hB; ext i j
      have h0 := congr_fun (hall ![1, 0]) i; have h1 := congr_fun (hall ![0, 1]) i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero,
        zero_add, Pi.zero_apply] at h0 h1
      fin_cases j
      · exact h0
      · exact h1
    obtain ⟨v, hv⟩ := hex
    have hgv : 0 < gauge K (B.mulVec v) := lt_of_le_of_ne (hnn _) (Ne.symm ((hzero _).not.mpr hv))
    by_contra h; have hle := not_lt.mp h
    have h0 : opNorm K B = 0 := le_antisymm hle (hop_nn B)
    linarith [hop_bound B v, show opNorm K B * gauge K v = 0 by rw [h0, zero_mul]]
  have hop_smul : ∀ (c : ℝ) B, opNorm K (c • B) = |c| * opNorm K B := fun c B => by
    refine le_antisymm (hop_le _ _ (mul_nonneg (abs_nonneg c) (hop_nn B)) fun x hx => ?_) ?_
    · rw [Matrix.smul_mulVec, hsmul]
      exact mul_le_mul_of_nonneg_left (hle_mem B x hx) (abs_nonneg c)
    · by_cases hc : c = 0
      · simp [hc, hop_nn]
      · have hca : 0 < |c| := abs_pos.mpr hc
        rw [mul_comm, ← le_div_iff₀ hca, div_eq_inv_mul]
        refine hop_le _ _ (mul_nonneg (inv_nonneg.mpr hca.le) (hop_nn _)) fun x hx => ?_
        have h1 := hle_mem (c • B) x hx
        rw [Matrix.smul_mulVec, hsmul] at h1
        exact (le_inv_mul_iff₀ hca).mpr h1
  have hop_mul : ∀ B1 B2, opNorm K (B1 * B2) ≤ opNorm K B1 * opNorm K B2 := fun B1 B2 =>
    hop_le _ _ (mul_nonneg (hop_nn B1) (hop_nn B2)) fun x hx => by
      rw [← Matrix.mulVec_mulVec]
      exact (hop_bound B1 _).trans (mul_le_mul_of_nonneg_left (hle_mem B2 x hx) (hop_nn B1))
  have hop_one : opNorm K 1 = 1 := by
    refine le_antisymm (hop_le 1 1 zero_le_one fun x hx => by
      rw [Matrix.one_mulVec]; exact (hmem x).mp hx) ?_
    have h1 := hop_pos 1 (fun h => by have := congr_fun (congr_fun h 0) 0; norm_num at this)
    have h2 := hop_mul 1 1; rw [Matrix.one_mul] at h2; nlinarith
  have hop_cont : Continuous fun p : R4 => opNorm K (toMat4 p) := by
    obtain ⟨R, hRbdd⟩ := isBounded_iff_forall_norm_le.mp hK.2.1.isBounded
    let C : ℝ := 2 * c2 * max R 1
    have hC : 0 < C := by positivity
    have hsub : ∀ B1 B2 : Mat2, opNorm K B1 ≤ opNorm K B2 + C * matNorm (B1 - B2) := by
      intro B1 B2
      refine hop_le B1 _ (add_nonneg (hop_nn B2) (mul_nonneg hC.le (matNorm_nonneg _))) fun x hx =>
        ?_
      rw [show B1.mulVec x = (B1 - B2).mulVec x + B2.mulVec x by
        rw [Matrix.sub_mulVec, sub_add_cancel]]
      refine (hadd _ _).trans ?_
      rw [add_comm]; refine add_le_add (hle_mem B2 x hx) ((hupper _).trans ?_)
      have hnx : ‖x‖ ≤ max R 1 := (hRbdd x hx).trans (le_max_left _ _)
      have hmv : ‖(B1 - B2).mulVec x‖ ≤ 2 * matNorm (B1 - B2) * max R 1 := by
        have hmn0 : 0 ≤ matNorm (B1 - B2) := matNorm_nonneg _
        have hR0 : 0 ≤ max R 1 := le_trans zero_le_one (le_max_right _ _)
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs]
        have hx0 : |x 0| ≤ max R 1 := (norm_le_pi_norm x 0).trans hnx
        have hx1 : |x 1| ≤ max R 1 := (norm_le_pi_norm x 1).trans hnx
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have p0 := mul_le_mul (abs_le_matNorm (B1 - B2) i 0) hx0 (abs_nonneg _) (matNorm_nonneg _)
        have p1 := mul_le_mul (abs_le_matNorm (B1 - B2) i 1) hx1 (abs_nonneg _) (matNorm_nonneg _)
        linarith
      calc c2 * ‖(B1 - B2).mulVec x‖ ≤ c2 * (2 * matNorm (B1 - B2) * max R 1) :=
            mul_le_mul_of_nonneg_left hmv hc2.le
        _ = C * matNorm (B1 - B2) := by dsimp [C]; ring
    refine Metric.continuous_iff.mpr fun p ε hε => ⟨ε / C, div_pos hε hC, fun q hq => ?_⟩
    rw [Real.dist_eq]
    have hmn : ∀ a b : R4, dist a b < ε / C → matNorm (toMat4 a - toMat4 b) < ε / C := by
      intro a b hab
      rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hab
      simp only [Real.dist_eq] at hab
      dsimp [matNorm, toMat4]
      exact max_lt (max_lt hab.1.1 hab.1.2) (max_lt hab.2.1 hab.2.2)
    have h1 := (mul_lt_mul_of_pos_left (hmn q p hq) hC).trans_eq (mul_div_cancel₀ ε hC.ne')
    have h2 := (mul_lt_mul_of_pos_left (hmn p q (by rwa [dist_comm])) hC).trans_eq
      (mul_div_cancel₀ ε hC.ne')
    exact abs_lt.mpr ⟨by linarith [hsub (toMat4 p) (toMat4 q)],
      by linarith [hsub (toMat4 q) (toMat4 p)]⟩
  exact ⟨hop_nn, hop_pos, hop_bound, hop_le, hop_smul, hop_mul, hop_one, hop_cont⟩

private lemma mem_rset_smul_iff {K : Set (Fin 2 → ℝ)} (hK : IsSymmBody K)
    {ε r lam : ℝ} {B : Mat2} (hε : ε ^ 2 = 1) (hB : B.det = ε) (hr : 0 < r) (hlam : 0 < lam) :
    (fun i j => (r • B) i j) ∈ Rset K lam ↔
      opNorm K (invSL ε B) / lam ≤ r ∧ r ≤ lam / opNorm K B := by
  obtain ⟨-, hsmul, -, hmem, -, -, -⟩ := gauge_props hK
  obtain ⟨-, hop_pos, hop_bound, hop_le, hop_smul, -, -, -⟩ := opNorm_props hK
  have hBne : B ≠ 0 := fun h => by
    rw [h, Matrix.det_zero] at hB; rw [← hB] at hε; norm_num at hε
  have hIne : invSL ε B ≠ 0 := fun h => by
    have := mul_invSL hε hB; rw [h, Matrix.mul_zero] at this
    have := congr_fun (congr_fun this 0) 0; norm_num at this
  have hmB : 0 < opNorm K B := hop_pos B hBne
  have hmI : 0 < opNorm K (invSL ε B) := hop_pos _ hIne
  have hof : Matrix.of (fun i j => (r • B) i j) = r • B := by ext i j; rfl
  have h1_iff : ((fun x => (r • B).mulVec x) '' K ⊆ lam • K) ↔ r ≤ lam / opNorm K B := by
    rw [le_div_iff₀ hmB, mul_comm]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hop_le (r • B) lam hlam.le fun x hx => by
        obtain ⟨u, hu, hux⟩ := h ⟨x, hx, rfl⟩
        dsimp only at hux
        rw [← hux, hsmul, abs_of_pos hlam]
        exact mul_le_of_le_one_right hlam.le ((hmem u).mp hu)
      rwa [hop_smul, abs_of_pos hr, mul_comm] at this
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨lam⁻¹ • (r • B).mulVec x, (hmem _).mpr ?_, smul_inv_smul₀ hlam.ne' _⟩
      rw [hsmul, abs_of_pos (inv_pos.mpr hlam), inv_mul_le_iff₀ hlam, mul_one,
        Matrix.smul_mulVec, hsmul, abs_of_pos hr]
      refine (mul_le_mul_of_nonneg_left (hop_bound B x) hr.le).trans ?_
      rw [← mul_assoc]
      exact (mul_le_of_le_one_right (mul_nonneg hr.le hmB.le) ((hmem x).mp hx)).trans
        (by linarith)
  have h2_iff : (lam⁻¹ • K ⊆ (fun x => (r • B).mulVec x) '' K) ↔
      opNorm K (invSL ε B) / lam ≤ r := by
    rw [div_le_iff₀ hlam]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine hop_le (invSL ε B) (r * lam) (by positivity) fun x hx => ?_
      obtain ⟨u, hu, hux⟩ := h ⟨x, hx, rfl⟩
      have hiu : (invSL ε B).mulVec x = (r * lam) • u := by
        have h1 := congr_arg (fun v => lam • (invSL ε B).mulVec v) hux
        simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          invSL_mul hε hB, Matrix.one_mulVec, smul_smul] at h1
        rw [mul_inv_cancel₀ hlam.ne', one_smul] at h1
        rw [← h1, mul_comm]
      rw [hiu, hsmul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) ((hmem u).mp hu)
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨(r * lam)⁻¹ • (invSL ε B).mulVec x, (hmem _).mpr ?_, ?_⟩
      · rw [hsmul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
        exact (hop_bound (invSL ε B) x).trans
          ((mul_le_of_le_one_right hmI.le ((hmem x).mp hx)).trans h)
      · dsimp only
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          mul_invSL hε hB, Matrix.one_mulVec, smul_smul]
        congr 1; field_simp
  change _ ∧ _ ↔ _; rw [hof, h2_iff, h1_iff]

private lemma measurableSet_rsetPos_rsetNeg {K : Set (Fin 2 → ℝ)} (hK : IsSymmBody K)
    {lam : ℝ} (hlam : 0 < lam) :
    MeasurableSet (RsetPos K lam) ∧ MeasurableSet (RsetNeg K lam) := by
  obtain ⟨-, hop_pos, -, -, hop_smul, -, -, hop_cont⟩ := opNorm_props hK
  have hopM_c : Continuous fun A : Fin 2 → Fin 2 → ℝ => opNorm K (Matrix.of A) := by
    have : (fun A : Fin 2 → Fin 2 → ℝ => opNorm K (Matrix.of A)) =
        (fun p : R4 => opNorm K (toMat4 p)) ∘ fun A => ((A 0 0, A 0 1), (A 1 0, A 1 1)) := by
      ext A; rw [← toMat4_mat4Equiv A]; rfl
    rw [this]; exact hop_cont.comp (by fun_prop)
  have hadj_c : Continuous fun A : Fin 2 → Fin 2 → ℝ => opNorm K (adj2 (Matrix.of A)) := by
    have : (fun A : Fin 2 → Fin 2 → ℝ => opNorm K (adj2 (Matrix.of A))) =
        (fun p : R4 => opNorm K (toMat4 p)) ∘
          fun A => ((A 1 1, -A 0 1), (-A 1 0, A 0 0)) := by
      ext A; dsimp only [Function.comp_def]; congr 1
    rw [this]; exact hop_cont.comp (by fun_prop)
  have hdet_c : Continuous fun A : Fin 2 → Fin 2 → ℝ => (Matrix.of A).det := by
    simp only [Matrix.det_fin_two, Matrix.of_apply]; fun_prop
  have hm : ∀ (ε : ℝ), ε ^ 2 = 1 →
      MeasurableSet {A ∈ Rset K lam | 0 < ε * (Matrix.of A).det} := fun ε hε => by
    have hchar : {A ∈ Rset K lam | 0 < ε * (Matrix.of A).det} =
        {A : Fin 2 → Fin 2 → ℝ | 0 < ε * (Matrix.of A).det} ∩
          ({A | opNorm K (Matrix.of A) ≤ lam} ∩
           {A | opNorm K (adj2 (Matrix.of A)) ≤ lam * (ε * (Matrix.of A).det)}) := by
      ext A; simp only [mem_inter_iff]
      by_cases hd : 0 < ε * (Matrix.of A).det
      · let r : ℝ := √(ε * (Matrix.of A).det)
        have hr : 0 < r := Real.sqrt_pos.mpr hd
        have hr2 : r ^ 2 = ε * (Matrix.of A).det := Real.sq_sqrt hd.le
        let B : Mat2 := r⁻¹ • Matrix.of A
        have hBd : B.det = ε := by
          change (r⁻¹ • Matrix.of A).det = ε
          rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hr2]
          have hne : (Matrix.of A).det ≠ 0 := fun h => by simp [h] at hd
          have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
          field_simp [hne, hε0]; linear_combination -hε
        have hAeq : A = fun i j => (r • B) i j := by
          ext i j; dsimp [B]; rw [mul_inv_cancel_left₀ hr.ne']
        have hiff := mem_rset_smul_iff hK hε hBd hr hlam
        rw [← hAeq] at hiff
        have he1 : opNorm K (Matrix.of A) = r * opNorm K B := by
          have : Matrix.of A = r • B := by ext i j; dsimp [B]; rw [mul_inv_cancel_left₀ hr.ne']
          rw [this, hop_smul, abs_of_pos hr]
        have he2 : opNorm K (invSL ε B) = r⁻¹ * opNorm K (adj2 (Matrix.of A)) := by
          have habs : |ε| = 1 := abs_eq_one_of_sq hε
          have hadj : adj2 B = r⁻¹ • adj2 (Matrix.of A) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [B, adj2]
          dsimp [invSL]; rw [hadj, hop_smul, hop_smul, habs, one_mul, abs_of_pos (inv_pos.mpr hr)]
        have hBpos : 0 < opNorm K B := hop_pos B
          (fun h => by rw [h, Matrix.det_zero] at hBd; rw [← hBd] at hε; norm_num at hε)
        change (_ ∈ Rset K lam ∧ 0 < ε * (Matrix.of A).det) ↔
          0 < ε * (Matrix.of A).det ∧ opNorm K (Matrix.of A) ≤ lam ∧
            opNorm K (adj2 (Matrix.of A)) ≤ lam * (ε * (Matrix.of A).det)
        simp only [hd, true_and, and_true, hiff, he1, he2]
        rw [div_le_iff₀ hlam, le_div_iff₀ hBpos]
        refine ⟨fun ⟨g1, g2⟩ => ⟨g2, ?_⟩, fun ⟨g2, g1⟩ => ⟨?_, g2⟩⟩
        · have h1 := (inv_mul_le_iff₀ hr).mp g1
          rwa [← mul_assoc, ← sq, hr2, mul_comm _ lam] at h1
        · rw [inv_mul_le_iff₀ hr, ← mul_assoc, ← sq, hr2, mul_comm _ lam]; exact g1
      · simp [hd]
    rw [hchar]
    exact (isOpen_lt continuous_const (by fun_prop)).measurableSet.inter
      ((isClosed_le hopM_c continuous_const).measurableSet.inter
       (isClosed_le hadj_c (by fun_prop)).measurableSet)
  exact ⟨by convert hm 1 (by norm_num) using 1; ext A; simp [RsetPos],
    by convert hm (-1) (by norm_num) using 1; ext A; simp [RsetNeg]⟩

/-- Condition-number sublevel set `{B ∈ SL±(2, ℝ) : det B = ε ∧ M_K(B) M_K(B⁻¹) ≤ τ²}`. -/
private def condSet (K : Set (Fin 2 → ℝ)) (ε τ : ℝ) : Set Mat2 :=
  {B | B.det = ε ∧ opNorm K B * opNorm K (invSL ε B) ≤ τ ^ 2}

private lemma one_le_cond {K : Set (Fin 2 → ℝ)} (hK : IsSymmBody K)
    {ε : ℝ} {B : Mat2} (hε : ε ^ 2 = 1) (hB : B.det = ε) :
    1 ≤ opNorm K B * opNorm K (invSL ε B) := by
  obtain ⟨-, -, -, -, -, hmul, hone, -⟩ := opNorm_props hK
  calc (1 : ℝ) = opNorm K (B * invSL ε B) := by rw [mul_invSL hε hB, hone]
    _ ≤ opNorm K B * opNorm K (invSL ε B) := hmul _ _

/-- Radial integration and condition-number layer-cake identity. -/
private lemma radial_cond_lintegral {a b lam : ℝ} (ha : 1 ≤ a) (hb : 0 < b) (hlam : 1 ≤ lam) :
    (∫⁻ r in Ioi (0 : ℝ),
        if (a / b) / lam ≤ r ∧ r ≤ lam / b then ENNReal.ofReal (2 / r) else 0) =
      4 * ∫⁻ τ in Ioo 1 lam, if a ≤ τ ^ 2 then ENNReal.ofReal τ⁻¹ else 0 := by
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hlog_int : ∀ u v : ℝ, 0 < u → u ≤ v →
      ∫⁻ t in Ioo u v, ENNReal.ofReal t⁻¹ = ENNReal.ofReal (Real.log v - Real.log u) := by
    intro u v hu huv
    have hiv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume u v :=
      (continuousOn_inv₀.mono fun t ht =>
        (lt_of_lt_of_le hu ht.1).ne').intervalIntegrable_of_Icc huv
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp hiv)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
          inv_nonneg.mpr (hu.trans ht.1).le),
      ← intervalIntegral.integral_of_le huv,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => Real.hasDerivAt_log (by rw [uIcc_of_le huv] at ht; linarith [ht.1])) hiv]
  by_cases hle : a ≤ lam ^ 2
  · let r1 : ℝ := a / b / lam
    let r2 : ℝ := lam / b
    have hr1 : 0 < r1 := by positivity
    have hr12 : r1 ≤ r2 := by
      dsimp [r1, r2]; rw [div_le_iff₀ hlam0, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by rwa [← sq]) hb.le
    have hlhs : (∫⁻ r in Ioi (0 : ℝ),
        if r1 ≤ r ∧ r ≤ r2 then ENNReal.ofReal (2 / r) else 0) =
        ENNReal.ofReal (2 * Real.log (lam ^ 2 / a)) := by
      have hset : Icc r1 r2 ∩ Ioi (0 : ℝ) = Icc r1 r2 :=
        inter_eq_left.mpr fun _ h => lt_of_lt_of_le hr1 h.1
      have hind : (fun r : ℝ => if r1 ≤ r ∧ r ≤ r2 then ENNReal.ofReal (2 / r) else 0) =
          (Icc r1 r2).indicator (fun r => ENNReal.ofReal (2 / r)) := by
        ext r; by_cases h : r1 ≤ r ∧ r ≤ r2 <;> simp [h]
      rw [hind, lintegral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, hset,
        ← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := r1) (b := r2))]
      have hmul2 : ∫⁻ r in Ioo r1 r2, ENNReal.ofReal (2 / r) =
          ENNReal.ofReal 2 * ∫⁻ r in Ioo r1 r2, ENNReal.ofReal r⁻¹ := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
        rw [← ENNReal.ofReal_mul (by norm_num), div_eq_mul_inv]
      rw [hmul2, hlog_int r1 r2 hr1 hr12, ← ENNReal.ofReal_mul (by norm_num),
        ← Real.log_div (by positivity) hr1.ne']
      congr 2; dsimp [r1, r2]; field_simp
    have hsa1 : 1 ≤ √a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha
    have hsal : √a ≤ lam := by rw [← Real.sqrt_sq hlam0.le]; exact Real.sqrt_le_sqrt hle
    have hrhs : 4 * (∫⁻ τ in Ioo 1 lam, if a ≤ τ ^ 2 then ENNReal.ofReal τ⁻¹ else 0) =
        ENNReal.ofReal (2 * Real.log (lam ^ 2 / a)) := by
      have hae : (Ioo 1 lam ∩ {τ : ℝ | a ≤ τ ^ 2} : Set ℝ) =ᵐ[volume] Ioo (√a) lam := by
        filter_upwards [Ioo_ae_eq_Ico (a := √a) (b := lam)] with τ hτ
        exact propext ⟨fun ⟨⟨h1, h2⟩, h3⟩ => hτ.mpr ⟨by
            rw [← Real.sqrt_sq (zero_lt_one.trans h1).le]; exact Real.sqrt_le_sqrt h3, h2⟩,
          fun ⟨h1, h2⟩ => ⟨⟨lt_of_le_of_lt hsa1 h1, h2⟩,
            (Real.sq_sqrt ha0.le).symm.trans_le (sq_le_sq' (by linarith) h1.le)⟩⟩
      have hm : MeasurableSet {τ : ℝ | a ≤ τ ^ 2} :=
        (isClosed_le continuous_const (by fun_prop)).measurableSet
      have hind : (fun τ : ℝ => if a ≤ τ ^ 2 then ENNReal.ofReal τ⁻¹ else 0) =
          {τ : ℝ | a ≤ τ ^ 2}.indicator (fun τ => ENNReal.ofReal τ⁻¹) := by
        ext τ; by_cases h : a ≤ τ ^ 2 <;>
          simp [h]
      rw [hind, lintegral_indicator hm, Measure.restrict_restrict hm, inter_comm,
        Measure.restrict_congr_set hae, hlog_int (√a) lam (lt_of_lt_of_le zero_lt_one hsa1) hsal,
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      rw [Real.log_sqrt ha0.le, Real.log_div (by positivity) ha0.ne', Real.log_pow]
      push_cast; ring
    rw [hlhs, hrhs]
  · have hle' : lam ^ 2 < a := not_le.mp hle
    have hl0 : (∫⁻ r in Ioi (0 : ℝ),
        if a / b / lam ≤ r ∧ r ≤ lam / b then ENNReal.ofReal (2 / r) else 0) = 0 := by
      refine (lintegral_congr fun r => ?_).trans lintegral_zero
      rw [if_neg]; rintro ⟨h1, h2⟩
      have h3 : a / b ≤ lam ^ 2 / b := by
        rw [div_le_iff₀ hlam0] at h1
        calc a / b ≤ r * lam := h1
          _ ≤ lam / b * lam := mul_le_mul_of_nonneg_right h2 hlam0.le
          _ = lam ^ 2 / b := by ring
      linarith [(div_le_div_iff_of_pos_right hb).mp h3]
    have hr0 : (∫⁻ τ in Ioo 1 lam, if a ≤ τ ^ 2 then ENNReal.ofReal τ⁻¹ else 0) = 0 :=
      setLIntegral_eq_zero measurableSet_Ioo fun τ hτ => if_neg fun h => by
        linarith [show τ ^ 2 < lam ^ 2 from sq_lt_sq' (by linarith [hτ.1, hτ.2]) hτ.2]
    rw [hl0, hr0, mul_zero]

private lemma abs_eig_le_opNorm {K : Set (Fin 2 → ℝ)} (hK : IsSymmBody K)
    {B : Mat2} {μ : ℝ} (hchar : μ ^ 2 - B.trace * μ + B.det = 0) (hne : 2 * μ ≠ B.trace) :
    |μ| ≤ opNorm K B := by
  obtain ⟨hnn, hsmul, -, -, hzero, -, -⟩ := gauge_props hK
  obtain ⟨-, -, hop_bound, -, -, -, -, -⟩ := opNorm_props hK
  let μ' : ℝ := B.trace - μ
  have hch : (B - μ • (1 : Mat2)) * (B - μ' • (1 : Mat2)) = 0 := by
    have hc := hchar; rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hc
    ext i j; fin_cases i <;> fin_cases j <;>
      (dsimp [μ']; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two])
    · linear_combination -hc
    · ring
    · ring
    · linear_combination -hc
  have hMne : B - μ' • (1 : Mat2) ≠ 0 := fun h => by
    have ht := congr_arg Matrix.trace h
    simp only [Matrix.trace_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one, Matrix.zero_apply, add_zero, μ'] at ht
    rw [Matrix.trace_fin_two] at hne; exact hne (by linarith)
  have hex : ∃ w : Fin 2 → ℝ, (B - μ' • (1 : Mat2)).mulVec w ≠ 0 := by
    by_contra h; have hall := fun w => not_not.mp (not_exists.mp h w); apply hMne; ext i j
    have h0 := congr_fun (hall ![1, 0]) i; have h1 := congr_fun (hall ![0, 1]) i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add,
      Pi.zero_apply] at h0 h1
    fin_cases j
    · exact h0
    · exact h1
  obtain ⟨w, hw⟩ := hex
  let v := (B - μ' • (1 : Mat2)).mulVec w
  have heig : B.mulVec v = μ • v := by
    have h0 : ((B - μ • (1 : Mat2)) * (B - μ' • (1 : Mat2))).mulVec w = 0 := by
      rw [hch, Matrix.zero_mulVec]
    rwa [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at h0
  have hgv : 0 < gauge K v := lt_of_le_of_ne (hnn v) (Ne.symm ((hzero v).not.mpr hw))
  have hb := hop_bound B v; rw [heig, hsmul] at hb
  exact le_of_mul_le_mul_right hb hgv

private lemma abs_trace_le_of_sl2_cond {K : Set (Fin 2 → ℝ)} (hK : IsSymmBody K)
    {C : Mat2} {s : ℝ} (hC : C.det = 1) (hs : 1 ≤ s)
    (hcond : opNorm K C * opNorm K (adj2 C) ≤ s ^ 2) :
    |C.trace| ≤ s + s⁻¹ := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  by_cases h2 : |C.trace| ≤ 2
  · have := mul_inv_cancel₀ hs0.ne'; nlinarith [sq_nonneg (s - 1)]
  · have h2lt : 2 < |C.trace| := not_le.mp h2
    have hdisc : 0 < C.trace ^ 2 - 4 := by nlinarith [sq_abs C.trace]
    let d : ℝ := √(C.trace ^ 2 - 4)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc
    have hd2 : d ^ 2 = C.trace ^ 2 - 4 := Real.sq_sqrt hdisc.le
    let μ : ℝ := if 0 ≤ C.trace then (C.trace + d) / 2 else (C.trace - d) / 2
    have hμ_abs : |μ| = (|C.trace| + d) / 2 := by
      by_cases ht : 0 ≤ C.trace
      · simp only [μ, if_pos ht, abs_of_nonneg ht]; exact abs_of_pos (by linarith)
      · have htn : C.trace < 0 := not_le.mp ht
        simp only [μ, if_neg ht, abs_of_neg htn]; rw [abs_of_neg (by linarith)]; ring
    have hμ1 : 1 < |μ| := by rw [hμ_abs]; linarith
    have hchar1 : μ ^ 2 - C.trace * μ + C.det = 0 := by
      rw [hC]; by_cases ht : 0 ≤ C.trace
      · simp only [μ, if_pos ht]; nlinarith
      · simp only [μ, if_neg ht]; nlinarith
    have hne1 : 2 * μ ≠ C.trace := by
      by_cases ht : 0 ≤ C.trace
      · simp only [μ, if_pos ht]; linarith
      · simp only [μ, if_neg ht]; linarith
    have hle1 : |μ| ≤ opNorm K C := abs_eig_le_opNorm hK hchar1 hne1
    have hadj_tr : (adj2 C).trace = C.trace := by simp [adj2, Matrix.trace_fin_two, add_comm]
    have hadj_det : (adj2 C).det = 1 := by
      simpa [invSL] using det_invSL (ε := 1) (by norm_num) hC
    have hle2 : |μ| ≤ opNorm K (adj2 C) :=
      abs_eig_le_opNorm hK (by rw [hadj_tr, hadj_det, ← hC]; exact hchar1)
        (by rw [hadj_tr]; exact hne1)
    have hμs : |μ| ≤ s := by
      have : |μ| ^ 2 ≤ s ^ 2 :=
        (show |μ| ^ 2 ≤ opNorm K C * opNorm K (adj2 C) by nlinarith).trans hcond
      nlinarith
    have hm0 : 0 < |μ| := by linarith
    have htr_eq : |C.trace| = |μ| + |μ|⁻¹ := by
      have hprod : |μ| * ((|C.trace| - d) / 2) = 1 := by rw [hμ_abs]; nlinarith [sq_abs C.trace]
      have hinv : |μ|⁻¹ = (|C.trace| - d) / 2 := by field_simp [hm0.ne']; linarith
      rw [hinv, hμ_abs]; ring
    rw [htr_eq]
    have hdiff : s + s⁻¹ - (|μ| + |μ|⁻¹) = (s - |μ|) * (s * |μ| - 1) / (s * |μ|) := by
      field_simp; ring
    linarith [show 0 ≤ (s - |μ|) * (s * |μ| - 1) / (s * |μ|) from
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)]

private lemma condSet_trace_bounds {K : Set (Fin 2 → ℝ)} (hK : IsSymmBody K)
    {ε τ : ℝ} (hε : ε ^ 2 = 1) (hτ : 1 ≤ τ) :
    (∀ B1 ∈ condSet K ε τ, ∀ B2 ∈ condSet K ε τ,
      |(B1 * invSL ε B2).trace| ≤ τ ^ 2 + (τ ^ 2)⁻¹ ∧
      |(B1 * B2).trace| ≤ τ ^ 2 + (τ ^ 2)⁻¹) ∧
    (ε = 1 → ∀ B ∈ condSet K ε τ, |B.trace| ≤ τ + τ⁻¹) ∧
    (ε = -1 → ∀ B ∈ condSet K ε τ, |B.trace| ≤ τ - τ⁻¹) := by
  obtain ⟨hop_nn, -, -, -, -, hop_mul, -, -⟩ := opNorm_props hK
  have hτ2 : 1 ≤ τ ^ 2 := by nlinarith
  have hadj_of_prod : ∀ P Q : Mat2, P.det = ε → Q.det = ε →
      adj2 (P * Q) = invSL ε Q * invSL ε P := fun P Q hP hQ => by
    have hPQ : (P * Q).det = 1 := by rw [Matrix.det_mul, hP, hQ, ← sq, hε]
    calc adj2 (P * Q) = adj2 (P * Q) * ((P * Q) * (invSL ε Q * invSL ε P)) := by
          rw [Matrix.mul_assoc P Q, ← Matrix.mul_assoc Q, mul_invSL hε hQ, Matrix.one_mul,
            mul_invSL hε hP, Matrix.mul_one]
      _ = (adj2 (P * Q) * (P * Q)) * (invSL ε Q * invSL ε P) := by rw [← Matrix.mul_assoc]
      _ = invSL ε Q * invSL ε P := by rw [adj2_mul, hPQ, one_smul, Matrix.one_mul]
  have hinv_inv : ∀ B : Mat2, B.det = ε → invSL ε (invSL ε B) = B := fun B hB => by
    calc invSL ε (invSL ε B) = (B * invSL ε B) * invSL ε (invSL ε B) := by
          rw [mul_invSL hε hB, Matrix.one_mul]
      _ = B * (invSL ε B * invSL ε (invSL ε B)) := by rw [Matrix.mul_assoc]
      _ = B := by rw [mul_invSL hε (det_invSL hε hB), Matrix.mul_one]
  refine ⟨fun B1 ⟨hd1, hc1⟩ B2 ⟨hd2, hc2⟩ => ⟨?_, ?_⟩,
    fun h1 B ⟨hd, hc⟩ => ?_, fun hm1 B ⟨hd, hc⟩ => ?_⟩
  · refine abs_trace_le_of_sl2_cond hK
      (by rw [Matrix.det_mul, hd1, det_invSL hε hd2, ← sq, hε]) hτ2 ?_
    rw [hadj_of_prod B1 (invSL ε B2) hd1 (det_invSL hε hd2), hinv_inv B2 hd2]
    have n1 := hop_nn B1; have n2 := hop_nn B2
    have n1' := hop_nn (invSL ε B1); have n2' := hop_nn (invSL ε B2)
    calc opNorm K (B1 * invSL ε B2) * opNorm K (B2 * invSL ε B1)
        ≤ (opNorm K B1 * opNorm K (invSL ε B2)) * (opNorm K B2 * opNorm K (invSL ε B1)) :=
          mul_le_mul (hop_mul _ _) (hop_mul _ _) (hop_nn _) (by positivity)
      _ = (opNorm K B1 * opNorm K (invSL ε B1)) * (opNorm K B2 * opNorm K (invSL ε B2)) := by ring
      _ ≤ τ ^ 2 * τ ^ 2 := mul_le_mul hc1 hc2 (by positivity) (by positivity)
      _ = (τ ^ 2) ^ 2 := by ring
  · refine abs_trace_le_of_sl2_cond hK (by rw [Matrix.det_mul, hd1, hd2, ← sq, hε]) hτ2 ?_
    rw [hadj_of_prod B1 B2 hd1 hd2]
    have n1 := hop_nn B1; have n2 := hop_nn B2
    have n1' := hop_nn (invSL ε B1); have n2' := hop_nn (invSL ε B2)
    calc opNorm K (B1 * B2) * opNorm K (invSL ε B2 * invSL ε B1)
        ≤ (opNorm K B1 * opNorm K B2) * (opNorm K (invSL ε B2) * opNorm K (invSL ε B1)) :=
          mul_le_mul (hop_mul _ _) (hop_mul _ _) (hop_nn _) (by positivity)
      _ = (opNorm K B1 * opNorm K (invSL ε B1)) * (opNorm K B2 * opNorm K (invSL ε B2)) := by ring
      _ ≤ τ ^ 2 * τ ^ 2 := mul_le_mul hc1 hc2 (by positivity) (by positivity)
      _ = (τ ^ 2) ^ 2 := by ring
  · subst h1; exact abs_trace_le_of_sl2_cond hK hd hτ (by simpa [invSL] using hc)
  · subst hm1
    let d : ℝ := √(B.trace ^ 2 + 4)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
    have hd2 : d ^ 2 = B.trace ^ 2 + 4 := Real.sq_sqrt (by positivity)
    let μ : ℝ := if 0 ≤ B.trace then (B.trace + d) / 2 else (B.trace - d) / 2
    have hμ_abs : |μ| = (|B.trace| + d) / 2 := by
      by_cases ht : 0 ≤ B.trace
      · simp only [μ, if_pos ht, abs_of_nonneg ht]; exact abs_of_pos (by linarith)
      · have htn : B.trace < 0 := not_le.mp ht
        simp only [μ, if_neg ht, abs_of_neg htn]; rw [abs_of_neg (by linarith)]; ring
    have hμ1 : 1 ≤ |μ| := by
      have : 2 ≤ d := by nlinarith
      rw [hμ_abs]; linarith [abs_nonneg B.trace]
    have hchar1 : μ ^ 2 - B.trace * μ + B.det = 0 := by
      rw [hd]; by_cases ht : 0 ≤ B.trace
      · simp only [μ, if_pos ht]; nlinarith
      · simp only [μ, if_neg ht]; nlinarith
    have hne1 : 2 * μ ≠ B.trace := by
      by_cases ht : 0 ≤ B.trace
      · simp only [μ, if_pos ht]; linarith
      · simp only [μ, if_neg ht]; linarith
    have hle1 : |μ| ≤ opNorm K B := abs_eig_le_opNorm hK hchar1 hne1
    have hItr : (invSL (-1) B).trace = -B.trace := by
      simp [invSL, adj2, Matrix.trace_fin_two, add_comm]
    have hIdet : (invSL (-1) B).det = -1 := det_invSL (by norm_num) hd
    have hle2 : |-μ| ≤ opNorm K (invSL (-1) B) :=
      abs_eig_le_opNorm hK (by rw [hItr, hIdet, ← hd]; linarith [hchar1])
        (by rw [hItr]; intro h; exact hne1 (by linarith))
    rw [abs_neg] at hle2
    have hμτ : |μ| ≤ τ := by
      have : |μ| ^ 2 ≤ τ ^ 2 :=
        (show |μ| ^ 2 ≤ opNorm K B * opNorm K (invSL (-1) B) by nlinarith).trans hc
      nlinarith
    have hm0 : 0 < |μ| := by linarith
    have htr_eq : |B.trace| = |μ| - |μ|⁻¹ := by
      have hprod : |μ| * ((d - |B.trace|) / 2) = 1 := by rw [hμ_abs]; nlinarith [sq_abs B.trace]
      have hinv : |μ|⁻¹ = (d - |B.trace|) / 2 := by field_simp [hm0.ne']; linarith
      rw [hinv, hμ_abs]; ring
    rw [htr_eq]; linarith [inv_anti₀ hm0 hμτ]

/-- Squared Euclidean operator norm of any `M ∈ SL±(2, ℝ)` in terms of its squared Frobenius
norm `F = ∑_{i, j} M_{ij}²`. -/
private lemma opNorm_disk_sq (M : Mat2) (F : ℝ) (hMd : M.det ^ 2 = 1)
    (hFdef : M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 = F) :
    opNorm disk M ^ 2 = (F + √(F ^ 2 - 4)) / 2 := by
  have hgauge_disk : ∀ x : Fin 2 → ℝ, gauge disk x = √(x 0 ^ 2 + x 1 ^ 2) := fun x => by
    obtain ⟨hnn, hsmul, -, hmem, hzero, -, -⟩ := gauge_props isSymmBody_disk
    by_cases hx : x 0 ^ 2 + x 1 ^ 2 = 0
    · have hx0 : x = 0 := by
        have h0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
        have h1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
        ext i; fin_cases i
        · exact h0
        · exact h1
      simp [hx0]
    · have hr : 0 < √(x 0 ^ 2 + x 1 ^ 2) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hx))
      have hle : gauge disk x ≤ √(x 0 ^ 2 + x 1 ^ 2) := by
        have h1 : (√(x 0 ^ 2 + x 1 ^ 2))⁻¹ • x ∈ disk := by
          change ((√(x 0 ^ 2 + x 1 ^ 2))⁻¹ * x 0) ^ 2 + ((√(x 0 ^ 2 + x 1 ^ 2))⁻¹ * x 1) ^ 2 ≤ 1
          have hsq := Real.sq_sqrt (show 0 ≤ x 0 ^ 2 + x 1 ^ 2 by positivity)
          field_simp; linarith
        have h2 := (hmem _).mp h1
        rw [hsmul, abs_of_pos (inv_pos.mpr hr)] at h2
        linarith [(inv_mul_le_iff₀ hr).mp h2]
      have hge : √(x 0 ^ 2 + x 1 ^ 2) ≤ gauge disk x := by
        have hg0 : 0 < gauge disk x := lt_of_le_of_ne (hnn x) fun h0 => by
          simp [(hzero x).mp h0.symm] at hx
        have h1 : (gauge disk x)⁻¹ • x ∈ disk := (hmem _).mpr (by
          rw [hsmul, abs_of_pos (inv_pos.mpr hg0), inv_mul_cancel₀ hg0.ne'])
        change ((gauge disk x)⁻¹ * x 0) ^ 2 + ((gauge disk x)⁻¹ * x 1) ^ 2 ≤ 1 at h1
        have h2 : x 0 ^ 2 + x 1 ^ 2 ≤ gauge disk x ^ 2 := by field_simp at h1; linarith
        rw [← Real.sqrt_sq hg0.le]; exact Real.sqrt_le_sqrt h2
      exact le_antisymm hle hge
  exact (show opNorm disk M ^ 2 = (F + √(F ^ 2 - 4)) / 2 from by
    have hMd' := hMd; rw [Matrix.det_fin_two] at hMd'
    have hF2 : 2 ≤ F := by
      rw [← hFdef]; rcases sq_eq_one_iff.mp hMd' with h1 | h1
      · nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]
      · nlinarith [sq_nonneg (M 0 0 + M 1 1), sq_nonneg (M 0 1 - M 1 0)]
    have hdisc : 0 ≤ F ^ 2 - 4 := by nlinarith
    let lp : ℝ := (F + √(F ^ 2 - 4)) / 2
    have hlp1 : 1 ≤ lp := by dsimp [lp]; linarith [Real.sqrt_nonneg (F ^ 2 - 4)]
    have hlp_char : lp ^ 2 - F * lp + 1 = 0 := by dsimp [lp]; nlinarith [Real.sq_sqrt hdisc]
    let q00 : ℝ := M 0 0 ^ 2 + M 1 0 ^ 2
    let q01 : ℝ := M 0 0 * M 0 1 + M 1 0 * M 1 1
    let q11 : ℝ := M 0 1 ^ 2 + M 1 1 ^ 2
    have hq_tr : q00 + q11 = F := by rw [← hFdef]; dsimp [q00, q11]; ring
    have hq_det : q00 * q11 - q01 ^ 2 = 1 := by dsimp [q00, q01, q11]; linear_combination hMd'
    have ha_sum : (lp - q00) + (lp - q11) = √(F ^ 2 - 4) := by dsimp [lp]; linarith
    have ha_prod : (lp - q00) * (lp - q11) = q01 ^ 2 := by
      linear_combination hlp_char - lp * hq_tr + hq_det
    have ha_nn : 0 ≤ lp - q00 ∧ 0 ≤ lp - q11 := by
      have hs : 0 ≤ (lp - q00) + (lp - q11) := by rw [ha_sum]; exact Real.sqrt_nonneg _
      have hp : 0 ≤ (lp - q00) * (lp - q11) := by rw [ha_prod]; positivity
      exact ⟨by nlinarith, by nlinarith⟩
    have hmv_sq : ∀ x : Fin 2 → ℝ, (M.mulVec x) 0 ^ 2 + (M.mulVec x) 1 ^ 2 =
        q00 * x 0 ^ 2 + 2 * q01 * x 0 * x 1 + q11 * x 1 ^ 2 := fun x => by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, q00, q01, q11]; ring
    obtain ⟨-, -, hop_bound, hop_le, -, -, -, -⟩ := opNorm_props isSymmBody_disk
    have hle : opNorm disk M ≤ √lp := by
      refine hop_le M (√lp) (by positivity) fun x (hx : x 0 ^ 2 + x 1 ^ 2 ≤ 1) => ?_
      rw [hgauge_disk]; refine Real.sqrt_le_sqrt ?_
      have hdiff : 0 ≤ lp * (x 0 ^ 2 + x 1 ^ 2) -
          (q00 * x 0 ^ 2 + 2 * q01 * x 0 * x 1 + q11 * x 1 ^ 2) := by
        by_cases ha : 0 < lp - q00
        · have : (lp - q00) * (lp * (x 0 ^ 2 + x 1 ^ 2) -
              (q00 * x 0 ^ 2 + 2 * q01 * x 0 * x 1 + q11 * x 1 ^ 2)) =
              ((lp - q00) * x 0 - q01 * x 1) ^ 2 := by linear_combination x 1 ^ 2 * ha_prod
          exact nonneg_of_mul_nonneg_right
            (by linarith [sq_nonneg ((lp - q00) * x 0 - q01 * x 1)]) ha
        · have ha0 : lp - q00 = 0 := le_antisymm (not_lt.mp ha) ha_nn.1
          have hq0 : q01 = 0 := sq_eq_zero_iff.mp (by rw [← ha_prod, ha0, zero_mul])
          have hql : q00 = lp := by linarith
          rw [hq0, hql, show lp * (x 0 ^ 2 + x 1 ^ 2) -
            (lp * x 0 ^ 2 + 2 * 0 * x 0 * x 1 + q11 * x 1 ^ 2) =
            (lp - q11) * x 1 ^ 2 by ring]
          exact mul_nonneg ha_nn.2 (sq_nonneg _)
      have hlp0 : 0 ≤ lp := le_trans zero_le_one hlp1
      rw [hmv_sq]
      calc q00 * x 0 ^ 2 + 2 * q01 * x 0 * x 1 + q11 * x 1 ^ 2
          ≤ lp * (x 0 ^ 2 + x 1 ^ 2) := by linarith [hdiff]
        _ ≤ lp := mul_le_of_le_one_right hlp0 hx
    have hge : √lp ≤ opNorm disk M := by
      have hex : ∃ v : Fin 2 → ℝ, v 0 ^ 2 + v 1 ^ 2 ≠ 0 ∧
          (lp - q00) * v 0 = q01 * v 1 ∧ q01 * v 0 = (lp - q11) * v 1 := by
        obtain ⟨a0, ha0e⟩ : ∃ a0 : ℝ, lp - q00 = a0 := ⟨_, rfl⟩
        obtain ⟨a1, ha1e⟩ : ∃ a1 : ℝ, lp - q11 = a1 := ⟨_, rfl⟩
        obtain ⟨b0, hb0e⟩ : ∃ b0 : ℝ, q01 = b0 := ⟨_, rfl⟩
        rw [ha0e, ha1e, hb0e] at ha_prod ⊢
        by_cases ha : a0 ≠ 0
        · refine ⟨![b0, a0], fun h => ha ?_, by dsimp; ring, by dsimp; linarith [ha_prod]⟩
          dsimp at h; exact sq_eq_zero_iff.mp (by linarith [sq_nonneg b0, sq_nonneg a0])
        · have ha0 : a0 = 0 := not_ne_iff.mp ha
          have hb0 : b0 = 0 := sq_eq_zero_iff.mp (by rw [← ha_prod, ha0, zero_mul])
          exact ⟨![1, 0], by norm_num, by simp [ha0, hb0], by simp [hb0]⟩
      obtain ⟨v, hv, he1, he2⟩ := hex
      have h1 := hop_bound M v
      rw [hgauge_disk, hgauge_disk, hmv_sq] at h1
      have heq : q00 * v 0 ^ 2 + 2 * q01 * v 0 * v 1 + q11 * v 1 ^ 2 =
          lp * (v 0 ^ 2 + v 1 ^ 2) := by
        linear_combination -v 0 * he1 + v 1 * he2
      have hlp0 : 0 ≤ lp := le_trans zero_le_one hlp1
      have hvp : 0 < √(v 0 ^ 2 + v 1 ^ 2) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hv))
      rw [heq, Real.sqrt_mul hlp0] at h1
      exact le_of_mul_le_mul_right h1 hvp
    rw [le_antisymm hle hge, Real.sq_sqrt (le_trans zero_le_one hlp1)])

/-- Exact Frobenius-norm characterization of `condSet disk ε τ` for `det B = ε ∈ {1, -1}`. -/
private lemma condSet_disk_iff {ε τ : ℝ} {B : Mat2}
    (hε : ε ^ 2 = 1) (hB : B.det = ε) (hτ : 1 ≤ τ) :
    B ∈ condSet disk ε τ ↔
      B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2 ≤ τ ^ 2 + (τ ^ 2)⁻¹ := by
  set F := B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2
  have hFI : (invSL ε B) 0 0 ^ 2 + (invSL ε B) 0 1 ^ 2 +
      (invSL ε B) 1 0 ^ 2 + (invSL ε B) 1 1 ^ 2 = F := by
    simp only [invSL, adj2, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc (ε * B 1 1) ^ 2 + (ε * -B 0 1) ^ 2 + (ε * -B 1 0) ^ 2 + (ε * B 0 0) ^ 2
        = ε ^ 2 * F := by dsimp [F]; ring
      _ = F := by rw [hε, one_mul]
  have hB2 := opNorm_disk_sq B F (by rw [hB]; exact hε) rfl
  have hI2 := opNorm_disk_sq (invSL ε B) F (by rw [det_invSL hε hB]; exact hε) hFI
  obtain ⟨hop_nn, -, -, -, -, -, -, -⟩ := opNorm_props isSymmBody_disk
  have heq_op : opNorm disk (invSL ε B) = opNorm disk B := by
    nlinarith [hop_nn B, hop_nn (invSL ε B)]
  have hF2 : 2 ≤ F := by
    have hd := hB; rw [Matrix.det_fin_two] at hd
    rcases sq_eq_one_iff.mp hε with rfl | rfl
    · nlinarith [sq_nonneg (B 0 0 - B 1 1), sq_nonneg (B 0 1 + B 1 0)]
    · nlinarith [sq_nonneg (B 0 0 + B 1 1), sq_nonneg (B 0 1 - B 1 0)]
  let lp := (F + √(F ^ 2 - 4)) / 2
  have hlp1 : 1 ≤ lp := by dsimp [lp]; linarith [Real.sqrt_nonneg (F ^ 2 - 4)]
  have hprod_eq : opNorm disk B * opNorm disk (invSL ε B) = lp := by
    rw [heq_op, ← sq]; exact hB2
  have hlp0 : 0 < lp := by linarith
  have hF_lp : F = lp + lp⁻¹ := by
    have hpm : lp * ((F - √(F ^ 2 - 4)) / 2) = 1 := by
      have hsq : √(F ^ 2 - 4) ^ 2 = F ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
      calc lp * ((F - √(F ^ 2 - 4)) / 2) = (F ^ 2 - √(F ^ 2 - 4) ^ 2) / 4 := by dsimp [lp]; ring
        _ = 1 := by rw [hsq]; ring
    have : lp⁻¹ = (F - √(F ^ 2 - 4)) / 2 := by field_simp [hlp0.ne']; linarith
    rw [this]; dsimp [lp]; ring
  change (B.det = ε ∧ opNorm disk B * opNorm disk (invSL ε B) ≤ τ ^ 2) ↔ F ≤ τ ^ 2 + (τ ^ 2)⁻¹
  rw [hB, hprod_eq, hF_lp]; simp only [true_and]
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hdiff : τ ^ 2 + (τ ^ 2)⁻¹ - (lp + lp⁻¹) =
      (τ ^ 2 - lp) * (τ ^ 2 * lp - 1) / (τ ^ 2 * lp) := by field_simp; ring
  have hden_p : 0 < τ ^ 2 * lp := mul_pos hτ2 (lt_of_lt_of_le zero_lt_one hlp1)
  have hτ2_1 : 1 ≤ τ ^ 2 := by nlinarith
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hnn : 0 ≤ (τ ^ 2 - lp) * (τ ^ 2 * lp - 1) / (τ ^ 2 * lp) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr h) (by nlinarith)) hden_p.le
    linarith
  · by_contra h; have hgt := not_le.mp h
    have hneg : (τ ^ 2 - lp) * (τ ^ 2 * lp - 1) / (τ ^ 2 * lp) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by nlinarith)) hden_p
    linarith


/-- Four-dimensional Lebesgue nullity of the three chart-boundary loci:
`{A 1 0 = 0}`, `{A 0 1 + A 1 0 = 0}`, and `{(tr A)² = 4 det A}`. -/
private lemma r4_boundary_null :
    volume {p : R4 | p.2.1 = 0} = 0 ∧
    volume {p : R4 | p.1.2 + p.2.1 = 0} = 0 ∧
    volume {p : R4 | (p.1.1 + p.2.2) ^ 2 = 4 * (p.1.1 * p.2.2 - p.1.2 * p.2.1)} = 0 := by
  have h1 : volume {p : R4 | p.2.1 = 0} = 0 := by
    have hm : MeasurableSet {p : R4 | p.2.1 = 0} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [show (volume : Measure R4) = (volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))
      from rfl, Measure.prod_apply hm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)).mpr
      (Eventually.of_forall fun _ => ?_)
    have : {q : ℝ × ℝ | q.1 = 0} = ({0} : Set ℝ) ×ˢ univ := by ext q; simp
    change volume {q : ℝ × ℝ | q.1 = 0} = 0
    rw [this, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hgraph_b : ∀ (S : Set R4), MeasurableSet S → (∀ p ∈ S, p.2.1 ≠ 0) →
      (∀ a c d : ℝ, c ≠ 0 → ∃ b0 : ℝ, ∀ b : ℝ, ((a, b), (c, d)) ∈ S → b = b0) →
      volume S = 0 := by
    intro S hSm hne hsing
    rw [show (volume : Measure R4) = (volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))
      from rfl, Measure.prod_apply_symm hSm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hSm)).mpr
      (Eventually.of_forall fun cd => ?_)
    by_cases hc : cd.1 = 0
    · have hemp : (Prod.mk · cd) ⁻¹' S = (∅ : Set (ℝ × ℝ)) := by
        ext ab; simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun h => hne _ h hc
      simp [hemp]
    · have hm3 : MeasurableSet {ab : ℝ × ℝ | (ab, cd) ∈ S} :=
        measurable_prodMk_left (measurable_swap hSm)
      change volume {ab : ℝ × ℝ | (ab, cd) ∈ S} = 0
      rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) from rfl,
        Measure.prod_apply hm3]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm3)).mpr
        (Eventually.of_forall fun a => ?_)
      obtain ⟨b1, hb1⟩ := hsing a cd.1 cd.2 hc
      exact measure_mono_null (fun b hb => mem_singleton_iff.mpr (hb1 b hb)) Real.volume_singleton
  have h2 : volume {p : R4 | p.1.2 + p.2.1 = 0} = 0 := by
    let S : Set R4 := {p | p.1.2 + p.2.1 = 0 ∧ p.2.1 ≠ 0}
    exact measure_mono_null (t := {p : R4 | p.2.1 = 0} ∪ S)
      (fun p hp => if hc : p.2.1 = 0 then Or.inl hc else Or.inr ⟨hp, hc⟩)
      (measure_union_null h1 (hgraph_b S
        ((isClosed_eq (by fun_prop) continuous_const).measurableSet.inter
          (isClosed_eq (by fun_prop) continuous_const).measurableSet.compl)
        (fun _ h => h.2) (fun _ c _ _ => ⟨-c, fun _ h => by linarith [h.1]⟩)))
  have h3 : volume {p : R4 | (p.1.1 + p.2.2) ^ 2 = 4 * (p.1.1 * p.2.2 - p.1.2 * p.2.1)} = 0 := by
    let S : Set R4 :=
      {p | (p.1.1 + p.2.2) ^ 2 = 4 * (p.1.1 * p.2.2 - p.1.2 * p.2.1) ∧ p.2.1 ≠ 0}
    exact measure_mono_null (t := {p : R4 | p.2.1 = 0} ∪ S)
      (fun p hp => if hc : p.2.1 = 0 then Or.inl hc else Or.inr ⟨hp, hc⟩)
      (measure_union_null h1 (hgraph_b S
        ((isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.inter
          (isClosed_eq (by fun_prop) continuous_const).measurableSet.compl)
        (fun _ h => h.2) (fun a c d hc => ⟨-((a - d) ^ 2) / (4 * c), fun b h => by
          have hc4 : 4 * c ≠ 0 := mul_ne_zero (by norm_num) hc
          field_simp [hc4]; linarith [h.1]⟩)))
  exact ⟨h1, h2, h3⟩

private noncomputable def matEll (z : ℝ × ℝ) : Mat2 :=
  !![-z.1 / z.2, (z.1 ^ 2 + z.2 ^ 2) / z.2; -1 / z.2, z.1 / z.2]

private noncomputable def unitEll (sgn T : ℝ) (z : ℝ × ℝ) : Mat2 :=
  (T / 2) • (1 : Mat2) + (sgn * √(4 - T ^ 2) / 2) • matEll z

private lemma unitEll_det {sgn T : ℝ} {z : ℝ × ℝ}
    (hsgn : sgn ^ 2 = 1) (hT : T ∈ Ioo (-2 : ℝ) 2) (hy : 0 < z.2) :
    (unitEll sgn T z).det = 1 := by
  have hy0 : z.2 ≠ 0 := hy.ne'
  have hsq : √(4 - T ^ 2) ^ 2 = 4 - T ^ 2 := Real.sq_sqrt (by nlinarith [hT.1, hT.2])
  simp only [unitEll, matEll, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul,
    mul_one, mul_zero, zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  generalize √(4 - T ^ 2) = s at hsq ⊢
  field_simp [hy0]
  linear_combination (4 - T ^ 2) * z.2 ^ 2 * hsgn + sgn ^ 2 * z.2 ^ 2 * hsq

private def domEll : Set R4 := (Ioi 0 ×ˢ Ioo (-2) 2) ×ˢ (univ ×ˢ Ioi 0)

private noncomputable def phiEll (sgn : ℝ) (p : R4) : R4 :=
  let r := p.1.1; let T := p.1.2; let x := p.2.1; let y := p.2.2
  let α := sgn * √(4 - T ^ 2) / 2
  ((r * (T / 2 - α * x / y), r * (α * (x ^ 2 + y ^ 2) / y)),
   (r * (-α / y), r * (T / 2 + α * x / y)))

private lemma toMat4_phiEll (sgn : ℝ) (p : R4) :
    toMat4 (phiEll sgn p) = p.1.1 • unitEll sgn p.1.2 p.2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one];
      dsimp [toMat4, phiEll, unitEll, matEll, Matrix.one_apply]; ring)

/-- Elliptic 4D Haar change of variables. -/
private lemma lintegral_elliptic_chart {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (g : R4 → ℝ≥0∞) :
    (∫⁻ q in {q : R4 | 0 < (toMat4 q).det ∧
        (toMat4 q).trace ^ 2 < 4 * (toMat4 q).det ∧ sgn * q.2.1 < 0},
        ENNReal.ofReal (|(toMat4 q).det| ^ 2)⁻¹ * g q) =
      ∫⁻ p in domEll,
        ENNReal.ofReal ((2 / p.1.1) * (√(4 - p.1.2 ^ 2) / 2) * (p.2.2 ^ 2)⁻¹) *
          g (phiEll sgn p) := by
  have hm_dom : MeasurableSet domEll :=
    (measurableSet_Ioi.prod measurableSet_Ioo).prod (MeasurableSet.univ.prod measurableSet_Ioi)
  have hsgn_ne : sgn ≠ 0 := fun h => by simp [h] at hsgn
  have himg : phiEll sgn '' domEll =
      {q : R4 | 0 < (toMat4 q).det ∧
        (toMat4 q).trace ^ 2 < 4 * (toMat4 q).det ∧ sgn * q.2.1 < 0} := by
    ext q; constructor
    · rintro ⟨p, ⟨⟨hr, hT⟩, ⟨-, hy⟩⟩, rfl⟩
      change 0 < p.1.1 at hr; change 0 < p.2.2 at hy
      have hd : (toMat4 (phiEll sgn p)).det = p.1.1 ^ 2 := by
        rw [toMat4_phiEll, Matrix.det_smul, Fintype.card_fin, unitEll_det hsgn hT hy, mul_one]
      have ht : (toMat4 (phiEll sgn p)).trace = p.1.1 * p.1.2 := by
        simp [phiEll, toMat4, Matrix.trace_fin_two]; ring
      have hs4 : 0 < √(4 - p.1.2 ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hT.1, hT.2])
      refine ⟨by rw [hd]; positivity,
        by have hT4 : p.1.2 ^ 2 < 4 := by nlinarith [hT.1, hT.2]
           rw [hd, ht, mul_pow]; nlinarith [mul_lt_mul_of_pos_left hT4 (sq_pos_of_pos hr)], ?_⟩
      change sgn * (p.1.1 * (-(sgn * √(4 - p.1.2 ^ 2) / 2) / p.2.2)) < 0
      rw [show sgn * (p.1.1 * (-(sgn * √(4 - p.1.2 ^ 2) / 2) / p.2.2)) =
        -(sgn ^ 2 * (p.1.1 * √(4 - p.1.2 ^ 2) / (2 * p.2.2))) by ring, hsgn, one_mul]
      exact neg_lt_zero.mpr (by positivity)
    · rintro ⟨hd, htr, hq21⟩
      let r : ℝ := √(toMat4 q).det
      have hr : 0 < r := Real.sqrt_pos.mpr hd
      have hr2 : r ^ 2 = (toMat4 q).det := Real.sq_sqrt hd.le
      let T : ℝ := (toMat4 q).trace / r
      have hT2 : T ^ 2 < 4 := by dsimp [T]; rw [div_pow, hr2, div_lt_iff₀ hd]; exact htr
      have hT : T ∈ Ioo (-2 : ℝ) 2 := ⟨by nlinarith, by nlinarith⟩
      let α : ℝ := sgn * √(4 - T ^ 2) / 2
      have hsα : 0 < sgn * α := by
        rw [show sgn * α = sgn ^ 2 * √(4 - T ^ 2) / 2 by dsimp [α]; ring, hsgn, one_mul]
        exact half_pos (Real.sqrt_pos.mpr (by linarith))
      have hq21_ne : q.2.1 ≠ 0 := fun h => by simp [h] at hq21
      let y : ℝ := -(r * α) / q.2.1
      have hy : 0 < y := by
        have : y = r * (sgn * α) * (-(sgn * q.2.1)) / (sgn ^ 2 * q.2.1 ^ 2) := by
          dsimp [y]; field_simp [hq21_ne, hsgn_ne]
        rw [this, hsgn, one_mul]
        exact div_pos (mul_pos (mul_pos hr hsα) (neg_pos.mpr hq21)) (sq_pos_of_ne_zero hq21_ne)
      let x : ℝ := (q.2.2 - q.1.1) / (-2 * q.2.1)
      refine ⟨((r, T), (x, y)), ⟨⟨hr, hT⟩, ⟨mem_univ _, hy⟩⟩, ?_⟩
      have hα_ne : α ≠ 0 := fun h => by simp [h] at hsα
      have hy_ne : y ≠ 0 := hy.ne'
      have hα2 : 4 * α ^ 2 = 4 - T ^ 2 := by
        dsimp [α]; rw [div_pow, mul_pow, hsgn, one_mul, Real.sq_sqrt (by linarith)]; ring
      have hrT : r * T = q.1.1 + q.2.2 := by
        dsimp [T]; rw [mul_div_cancel₀ _ hr.ne']; simp [toMat4, Matrix.trace_fin_two]
      have hdet_q : q.1.1 * q.2.2 - q.1.2 * q.2.1 = r ^ 2 := by
        simpa [toMat4, Matrix.det_fin_two] using hr2.symm
      have hry : r * (-α / y) = q.2.1 := by dsimp [y]; field_simp [hq21_ne, hr.ne', hα_ne]
      have hrx : r * (α * x / y) = (q.2.2 - q.1.1) / 2 := by
        dsimp [x, y]; field_simp [hq21_ne, hr.ne', hα_ne]
      have he00 : r * (T / 2 - α * x / y) = q.1.1 := by linarith
      have he11 : r * (T / 2 + α * x / y) = q.2.2 := by linarith
      have he01 : r * (α * (x ^ 2 + y ^ 2) / y) = q.1.2 := by
        have h1 : r * (T / 2 - α * x / y) * (r * (T / 2 + α * x / y)) -
            r * (α * (x ^ 2 + y ^ 2) / y) * (r * (-α / y)) = r ^ 2 := by
          have : r * (T / 2 - α * x / y) * (r * (T / 2 + α * x / y)) -
              r * (α * (x ^ 2 + y ^ 2) / y) * (r * (-α / y)) =
              r ^ 2 * (T ^ 2 + 4 * α ^ 2) / 4 := by field_simp [hy_ne]; ring
          rw [this, hα2]; ring
        rw [he00, he11, hry] at h1
        exact mul_right_cancel₀ hq21_ne (by linarith)
      exact Prod.ext (Prod.ext he00 he01) (Prod.ext hry he11)
  have hinj : InjOn (phiEll sgn) domEll := by
    rintro p1 ⟨⟨hr1, hT1⟩, ⟨-, hy1⟩⟩ p2 ⟨⟨hr2, hT2⟩, ⟨-, hy2⟩⟩ heq
    change 0 < p1.1.1 at hr1; change 0 < p2.1.1 at hr2
    change 0 < p1.2.2 at hy1; change 0 < p2.2.2 at hy2
    have hdr : p1.1.1 = p2.1.1 := by
      have h := congr_arg (fun q => (toMat4 q).det) heq
      simp only [toMat4_phiEll, Matrix.det_smul, Fintype.card_fin,
        unitEll_det hsgn hT1 hy1, unitEll_det hsgn hT2 hy2, mul_one] at h
      nlinarith
    have hdT : p1.1.2 = p2.1.2 := by
      have h := congr_arg (fun q => q.1.1 + q.2.2) heq
      have h1 : (phiEll sgn p1).1.1 + (phiEll sgn p1).2.2 = p1.1.1 * p1.1.2 := by
        dsimp [phiEll]; ring
      have h2 : (phiEll sgn p2).1.1 + (phiEll sgn p2).2.2 = p2.1.1 * p2.1.2 := by
        dsimp [phiEll]; ring
      rw [h1, h2, hdr] at h; exact mul_left_cancel₀ hr2.ne' h
    have hα_ne : sgn * √(4 - p2.1.2 ^ 2) / 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero hsgn_ne
        (Real.sqrt_pos.mpr (by nlinarith [hT2.1, hT2.2])).ne') (by norm_num)
    have hdy : p1.2.2 = p2.2.2 := by
      have h := congr_arg (fun q => q.2.1) heq
      dsimp only [phiEll] at h; rw [hdr, hdT] at h
      have h' := mul_left_cancel₀ hr2.ne' h
      have h1 : -(sgn * √(4 - p2.1.2 ^ 2) / 2) * p2.2.2 =
          -(sgn * √(4 - p2.1.2 ^ 2) / 2) * p1.2.2 := by
        have e1 := (div_eq_div_iff hy1.ne' hy2.ne').mp h'; linarith
      exact (mul_left_cancel₀ (neg_ne_zero.mpr hα_ne) h1).symm
    have hdx : p1.2.1 = p2.2.1 := by
      have h := congr_arg (fun q => q.2.2 - q.1.1) heq
      dsimp only [phiEll] at h; rw [hdr, hdT, hdy] at h
      generalize sgn * √(4 - p2.1.2 ^ 2) / 2 = α at hα_ne h
      have h1 : 2 * p2.1.1 * α * (p1.2.1 - p2.2.1) / p2.2.2 = 0 := by
        have : p2.1.1 * (p2.1.2 / 2 + α * p1.2.1 / p2.2.2) -
            p2.1.1 * (p2.1.2 / 2 - α * p1.2.1 / p2.2.2) -
            (p2.1.1 * (p2.1.2 / 2 + α * p2.2.1 / p2.2.2) -
             p2.1.1 * (p2.1.2 / 2 - α * p2.2.1 / p2.2.2)) =
            2 * p2.1.1 * α * (p1.2.1 - p2.2.1) / p2.2.2 := by ring
        linarith
      have h2 := (div_eq_zero_iff.mp h1).resolve_right hy2.ne'
      have h3 := (mul_eq_zero.mp h2).resolve_left
        (mul_ne_zero (mul_ne_zero two_ne_zero hr2.ne') hα_ne)
      linarith
    exact Prod.ext (Prod.ext hdr hdT) (Prod.ext hdx hdy)
  let dPhi : R4 → R4 →L[ℝ] R4 := fun p =>
    let r := p.1.1; let T := p.1.2; let x := p.2.1; let y := p.2.2
    let s := √(4 - T ^ 2); let α := sgn * s / 2; let dα := -(sgn * T) / (2 * s)
    mkCLM4
      ((T / 2 - α * x / y) • pr00 + (r * (1 / 2 - dα * x / y)) • pr01 +
        (-(r * α / y)) • pr10 + (r * α * x / y ^ 2) • pr11)
      ((α * (x ^ 2 + y ^ 2) / y) • pr00 + (r * dα * (x ^ 2 + y ^ 2) / y) • pr01 +
        (r * α * (2 * x) / y) • pr10 + (r * α * (y ^ 2 - x ^ 2) / y ^ 2) • pr11)
      ((-α / y) • pr00 + (-(r * dα) / y) • pr01 + (0 : ℝ) • pr10 + (r * α / y ^ 2) • pr11)
      ((T / 2 + α * x / y) • pr00 + (r * (1 / 2 + dα * x / y)) • pr01 +
        (r * α / y) • pr10 + (-(r * α * x) / y ^ 2) • pr11)
  have hderiv : ∀ p ∈ domEll, HasFDerivWithinAt (phiEll sgn) (dPhi p) domEll p := by
    rintro p ⟨⟨_, hT⟩, ⟨-, hy⟩⟩
    have hr_d : HasFDerivAt (fun q : R4 => q.1.1) pr00 p := pr00.hasFDerivAt
    have hT_d : HasFDerivAt (fun q : R4 => q.1.2) pr01 p := pr01.hasFDerivAt
    have hx_d : HasFDerivAt (fun q : R4 => q.2.1) pr10 p := pr10.hasFDerivAt
    have hy_d : HasFDerivAt (fun q : R4 => q.2.2) pr11 p := pr11.hasFDerivAt
    have h4T : 4 - p.1.2 ^ 2 ≠ 0 := (show 0 < 4 - p.1.2 ^ 2 by nlinarith [hT.1, hT.2]).ne'
    have hs_ne : √(4 - p.1.2 ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by nlinarith [hT.1, hT.2])).ne'
    have hy_ne : p.2.2 ≠ 0 := (hy : 0 < p.2.2).ne'
    have hα_d : HasFDerivAt (fun q : R4 => sgn * √(4 - q.1.2 ^ 2) / 2)
        ((-(sgn * p.1.2) / (2 * √(4 - p.1.2 ^ 2))) • pr01) p := by
      have hsub : HasDerivAt (fun t : ℝ => 4 - t ^ 2) (-2 * p.1.2) p.1.2 :=
        ((hasDerivAt_pow 2 p.1.2).const_sub 4).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun t : ℝ => sgn * √(4 - t ^ 2) / 2)
          (-(sgn * p.1.2) / (2 * √(4 - p.1.2 ^ 2))) p.1.2 :=
        (((hsub.sqrt h4T).const_mul sgn).div_const 2).congr_deriv
          (by field_simp [hs_ne])
      simpa only [Function.comp_def] using hd1.comp_hasFDerivAt p hT_d
    have hyi_d : HasFDerivAt (fun q : R4 => (q.2.2)⁻¹) ((-(p.2.2 ^ 2)⁻¹) • pr11) p := by
      simpa only [Function.comp_def] using (hasDerivAt_inv hy_ne).comp_hasFDerivAt p hy_d
    have hT2_d : HasFDerivAt (fun q : R4 => q.1.2 / 2) ((1 / 2 : ℝ) • pr01) p := by
      exact ((1 / 2 : ℝ) • pr01).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by simp [pr01]; ring)
    refine (hasFDerivAt_r4 ?_ ?_ ?_ ?_).hasFDerivWithinAt
    · exact ((hr_d.mul (hT2_d.sub ((hα_d.mul hx_d).mul hyi_d))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hy_ne, hs_ne]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiEll]; ring)
    · exact ((hr_d.mul ((hα_d.mul ((hx_d.pow 2).add (hy_d.pow 2))).mul hyi_d)).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hy_ne, hs_ne]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiEll]; ring)
    · exact ((hr_d.mul (hα_d.neg.mul hyi_d)).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hy_ne, hs_ne]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiEll]; ring)
    · exact ((hr_d.mul (hT2_d.add ((hα_d.mul hx_d).mul hyi_d))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hy_ne, hs_ne]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiEll]; ring)
  have hdet_dPhi : ∀ p ∈ domEll,
      |(dPhi p).det| = p.1.1 ^ 3 * √(4 - p.1.2 ^ 2) / p.2.2 ^ 2 := by
    rintro p ⟨⟨hr, hT⟩, ⟨-, hy⟩⟩
    change 0 < p.1.1 at hr; change 0 < p.2.2 at hy
    have h4T : 0 < 4 - p.1.2 ^ 2 := by nlinarith [hT.1, hT.2]
    have hs_pos : 0 < √(4 - p.1.2 ^ 2) := Real.sqrt_pos.mpr h4T
    have hs2 : √(4 - p.1.2 ^ 2) ^ 2 = 4 - p.1.2 ^ 2 := Real.sq_sqrt h4T.le
    have hval : (dPhi p).det = sgn ^ 3 * p.1.1 ^ 3 * √(4 - p.1.2 ^ 2) / p.2.2 ^ 2 := by
      rw [det_clm_r4 (dPhi p), det_fin4]
      have hv2 : ∀ a b c d : ℝ, ![a, b, c, d] 2 = c := fun _ _ _ _ => rfl
      have hv3 : ∀ a b c d : ℝ, ![a, b, c, d] 3 = d := fun _ _ _ _ => rfl
      simp only [dPhi, mkCLM4, basisR4, pr00, pr01, pr10, pr11, Matrix.of_apply,
        ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hv2, hv3, Fin.isValue]
      generalize √(4 - p.1.2 ^ 2) = s at hs_pos hs2 ⊢
      have hs0 := hs_pos.ne'; have hy0 := hy.ne'
      have hT2 : p.1.2 ^ 2 + s ^ 2 = 4 := by linarith
      trans sgn ^ 3 * p.1.1 ^ 3 * s * (p.1.2 ^ 2 + s ^ 2) / (4 * p.2.2 ^ 2)
      · field_simp [hs0, hy0]; ring
      · rw [hT2]; ring
    have habs_s : |sgn| = 1 := abs_eq_one_of_sq hsgn
    rw [hval, abs_div, abs_mul, abs_mul, abs_pow, habs_s, one_pow, one_mul,
      abs_of_pos (pow_pos hr 3), abs_of_pos hs_pos, abs_of_pos (sq_pos_of_pos hy)]
  have := volume_r4_isAddHaar
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm_dom hderiv hinj]
  refine setLIntegral_congr_fun hm_dom fun p ⟨⟨hr, hT⟩, ⟨_, hy⟩⟩ => ?_
  change 0 < p.1.1 at hr; change 0 < p.2.2 at hy
  clear hderiv hm_dom; have hd : (toMat4 (phiEll sgn p)).det = p.1.1 ^ 2 := by
    rw [toMat4_phiEll, Matrix.det_smul, Fintype.card_fin, unitEll_det hsgn hT hy, mul_one]
  rw [hdet_dPhi p ⟨⟨hr, hT⟩, ⟨mem_univ _, hy⟩⟩, hd, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (sq_pos_of_pos hr)]
  congr 2; field_simp [hr.ne', hy.ne']

private def matDS (w : ℝ × ℝ × ℝ) : Mat2 :=
  !![w.1, w.2.1 + w.2.2; w.2.1 - w.2.2, -w.1]

private noncomputable def unitDS (ε T : ℝ) (q : ℝ × ℝ) : Mat2 :=
  (T / 2) • (1 : Mat2) + (√(T ^ 2 - 4 * ε) / 2) • matDS (dsCyl q)

private lemma unitDS_det {ε T : ℝ} (hT : 0 < T ^ 2 - 4 * ε) (q : ℝ × ℝ) :
    (unitDS ε T q).det = ε := by
  have hsq : √(T ^ 2 - 4 * ε) ^ 2 = T ^ 2 - 4 * ε := Real.sq_sqrt hT.le
  have hsz : √(1 + q.2 ^ 2) ^ 2 = 1 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hcs := Real.sin_sq_add_cos_sq q.1
  simp only [unitDS, matDS, dsCyl, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul,
    mul_one, mul_zero, zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination -(1 / 4) * hsq -
    (1 / 4) * √(T ^ 2 - 4 * ε) ^ 2 * (Real.cos q.1 ^ 2 + Real.sin q.1 ^ 2) * hsz -
    (1 / 4) * √(T ^ 2 - 4 * ε) ^ 2 * (1 + q.2 ^ 2) * hcs

private def domDS (ε : ℝ) : Set R4 :=
  (Ioi 0 ×ˢ {T : ℝ | 0 < T ^ 2 - 4 * ε}) ×ˢ (Ioo 0 (2 * π) ×ˢ univ)

private noncomputable def phiDS (ε : ℝ) (p : R4) : R4 :=
  let r := p.1.1; let T := p.1.2; let β := √(T ^ 2 - 4 * ε) / 2; let w := dsCyl p.2
  ((r * (T / 2 + β * w.1), r * (β * (w.2.1 + w.2.2))),
   (r * (β * (w.2.1 - w.2.2)), r * (T / 2 - β * w.1)))

private lemma toMat4_phiDS (ε : ℝ) (p : R4) :
    toMat4 (phiDS ε p) = p.1.1 • unitDS ε p.1.2 p.2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one]; dsimp [toMat4, phiDS, unitDS, matDS, Matrix.one_apply];
      ring)

private lemma exists_angle_Ioo {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (hv : v ≠ 0) :
    ∃ φ ∈ Ioo (0 : ℝ) (2 * π), Real.cos φ = u ∧ Real.sin φ = v := by
  rcases lt_or_gt_of_ne hv with hvn | hvp
  · refine ⟨arccot (-u / -v) + π,
      ⟨by linarith [arccot_pos (-u / -v), Real.pi_pos],
       by linarith [arccot_lt_pi (-u / -v)]⟩, ?_⟩
    have hvn' : 0 < -v := by linarith
    have h1 : √(1 + (-u / -v) ^ 2) = (-v)⁻¹ := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hvn'.le)]; congr 1; field_simp; linarith
    exact ⟨by rw [Real.cos_add_pi, cos_arccot, h1]; field_simp,
      by rw [Real.sin_add_pi, sin_arccot, h1]; field_simp⟩
  · refine ⟨arccot (u / v),
      ⟨arccot_pos _, (arccot_lt_pi _).trans (by linarith [Real.pi_pos])⟩, ?_⟩
    have h1 : √(1 + (u / v) ^ 2) = v⁻¹ := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hvp.le)]; congr 1; field_simp; linarith
    exact ⟨by rw [cos_arccot, h1]; field_simp, by rw [sin_arccot, h1, inv_inv]⟩

private lemma angle_Ioo_unique {φ1 φ2 : ℝ} (h1 : φ1 ∈ Ioo 0 (2 * π)) (h2 : φ2 ∈ Ioo 0 (2 * π))
    (hc : Real.cos φ1 = Real.cos φ2) (hs : Real.sin φ1 = Real.sin φ2) : φ1 = φ2 := by
  have hcd : Real.cos (φ1 - φ2) = 1 := by
    rw [Real.cos_sub, hc, hs]; linarith [Real.sin_sq_add_cos_sq φ2]
  have hs2 : Real.sin ((φ1 - φ2) / 2) = 0 := by
    have h := Real.cos_two_mul ((φ1 - φ2) / 2)
    rw [show 2 * ((φ1 - φ2) / 2) = φ1 - φ2 by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq ((φ1 - φ2) / 2)]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Real.sin_pos_of_pos_of_lt_pi (show 0 < (φ2 - φ1) / 2 by linarith)
      (by linarith [h1.1, h2.2])
    rw [show (φ2 - φ1) / 2 = -((φ1 - φ2) / 2) by ring, Real.sin_neg, hs2, neg_zero] at this
    exact lt_irrefl 0 this
  · have := Real.sin_pos_of_pos_of_lt_pi (show 0 < (φ1 - φ2) / 2 by linarith)
      (by linarith [h1.2, h2.1])
    rw [hs2] at this; exact lt_irrefl 0 this

/-- Unified de Sitter 4D Haar change of variables (`ε = 1` hyperbolic, `ε = -1` reflection). -/
private lemma lintegral_deSitter_chart {ε : ℝ} (hε : ε ^ 2 = 1) (g : R4 → ℝ≥0∞) :
    (∫⁻ q in {q : R4 | 0 < ε * (toMat4 q).det ∧ 4 * (toMat4 q).det < (toMat4 q).trace ^ 2},
        ENNReal.ofReal (|(toMat4 q).det| ^ 2)⁻¹ * g q) =
      ∫⁻ p in domDS ε,
        ENNReal.ofReal ((2 / p.1.1) * (√(p.1.2 ^ 2 - 4 * ε) / 2)) * g (phiDS ε p) := by
  have hm_dom : MeasurableSet (domDS ε) :=
    (measurableSet_Ioi.prod (isOpen_lt continuous_const (by fun_prop)).measurableSet).prod
      (measurableSet_Ioo.prod MeasurableSet.univ)
  let U : Set R4 :=
    {q : R4 | 0 < ε * (toMat4 q).det ∧ 4 * (toMat4 q).det < (toMat4 q).trace ^ 2}
  have himg_sub : phiDS ε '' domDS ε ⊆ U := by
    rintro _ ⟨p, ⟨⟨hr, hT⟩, ⟨-, -⟩⟩, rfl⟩
    change 0 < p.1.1 at hr; change 0 < p.1.2 ^ 2 - 4 * ε at hT
    have hd : (toMat4 (phiDS ε p)).det = p.1.1 ^ 2 * ε := by
      rw [toMat4_phiDS, Matrix.det_smul, Fintype.card_fin, unitDS_det hT]
    have ht : (toMat4 (phiDS ε p)).trace = p.1.1 * p.1.2 := by
      simp [phiDS, toMat4, Matrix.trace_fin_two]; ring
    exact ⟨by rw [hd, mul_left_comm, ← sq, hε, mul_one]; positivity,
      by rw [hd, ht]; nlinarith [sq_pos_of_pos hr]⟩
  have hdiff_sub : U \ (phiDS ε '' domDS ε) ⊆ {q : R4 | q.1.2 + q.2.1 = 0} := by
    intro q ⟨⟨hd, htr⟩, hnot⟩
    by_contra hsum
    let r : ℝ := √(ε * (toMat4 q).det)
    have hr : 0 < r := Real.sqrt_pos.mpr hd
    have hr2 : r ^ 2 = ε * (toMat4 q).det := Real.sq_sqrt hd.le
    have hdet_q : (toMat4 q).det = ε * r ^ 2 := by rw [hr2, ← mul_assoc, ← sq, hε, one_mul]
    let T : ℝ := (toMat4 q).trace / r
    have hrT : r * T = q.1.1 + q.2.2 := by
      dsimp [T]; rw [mul_div_cancel₀ _ hr.ne']; simp [toMat4, Matrix.trace_fin_two]
    have hT : 0 < T ^ 2 - 4 * ε := by
      have : r ^ 2 * (T ^ 2 - 4 * ε) = (toMat4 q).trace ^ 2 - 4 * (toMat4 q).det := by
        rw [hdet_q]; dsimp [T]; field_simp [hr.ne']
      exact pos_of_mul_pos_right (by linarith) (sq_nonneg r)
    let β : ℝ := √(T ^ 2 - 4 * ε) / 2
    have hβ : 0 < β := half_pos (Real.sqrt_pos.mpr hT)
    have hβ2 : 4 * β ^ 2 = T ^ 2 - 4 * ε := by
      dsimp [β]; rw [div_pow, Real.sq_sqrt hT.le]; ring
    let w1 : ℝ := (q.1.1 - q.2.2) / (2 * r * β)
    let w2 : ℝ := (q.1.2 + q.2.1) / (2 * r * β)
    let z : ℝ := (q.1.2 - q.2.1) / (2 * r * β)
    have hw_eq : w1 ^ 2 + w2 ^ 2 = 1 + z ^ 2 := by
      have hrb : 2 * r * β ≠ 0 := by positivity
      have hdq : q.1.1 * q.2.2 - q.1.2 * q.2.1 = ε * r ^ 2 := by
        simpa [toMat4, Matrix.det_fin_two] using hdet_q
      have htr_e : q.1.1 + q.2.2 = r * T := hrT.symm
      dsimp [w1, w2, z]; field_simp [hrb]
      linear_combination -4 * hdq - r ^ 2 * hβ2 + (q.1.1 + q.2.2 + r * T) * htr_e
    let sz : ℝ := √(1 + z ^ 2)
    have hsz : 0 < sz := Real.sqrt_pos.mpr (by positivity)
    have hu2 : (w1 / sz) ^ 2 + (w2 / sz) ^ 2 = 1 := by
      have : (w1 / sz) ^ 2 + (w2 / sz) ^ 2 = (w1 ^ 2 + w2 ^ 2) / sz ^ 2 := by ring
      rw [this, hw_eq, show sz ^ 2 = 1 + z ^ 2 from Real.sq_sqrt (by positivity),
        div_self (by positivity)]
    obtain ⟨φ, hφ, hcφ, hsφ⟩ := exists_angle_Ioo hu2 (div_ne_zero (div_ne_zero hsum
      (by positivity)) hsz.ne')
    apply hnot
    refine ⟨((r, T), (φ, z)), ⟨⟨hr, hT⟩, ⟨hφ, mem_univ _⟩⟩, ?_⟩
    have hw1' : sz * Real.cos φ = w1 := by rw [hcφ, mul_div_cancel₀ _ hsz.ne']
    have hw2' : sz * Real.sin φ = w2 := by rw [hsφ, mul_div_cancel₀ _ hsz.ne']
    dsimp only [phiDS, dsCyl]; change (_, _) = _; rw [hw1', hw2']
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change r * (T / 2 + β * ((q.1.1 - q.2.2) / (2 * r * β))) = q.1.1
      field_simp [hr.ne', hβ.ne']; linarith [hrT]
    · change r * (β * ((q.1.2 + q.2.1) / (2 * r * β) + (q.1.2 - q.2.1) / (2 * r * β))) = q.1.2
      field_simp [hr.ne', hβ.ne']; ring
    · change r * (β * ((q.1.2 + q.2.1) / (2 * r * β) - (q.1.2 - q.2.1) / (2 * r * β))) = q.2.1
      field_simp [hr.ne', hβ.ne']; ring
    · change r * (T / 2 - β * ((q.1.1 - q.2.2) / (2 * r * β))) = q.2.2
      field_simp [hr.ne', hβ.ne']; linarith [hrT]
  have hae : (phiDS ε '' domDS ε : Set R4) =ᵐ[volume] U := by
    have hnull : volume (U \ (phiDS ε '' domDS ε)) = 0 :=
      measure_mono_null hdiff_sub r4_boundary_null.2.1
    have hcompl : ∀ᵐ q ∂volume, q ∉ U \ (phiDS ε '' domDS ε) :=
      ae_iff.mpr (by rw [show {q : R4 | ¬q ∉ U \ (phiDS ε '' domDS ε)} =
        U \ (phiDS ε '' domDS ε) by ext x; simp]; exact hnull)
    filter_upwards [hcompl] with q hq
    exact propext ⟨fun h => himg_sub h, fun h => by_contra fun hn => hq ⟨h, hn⟩⟩
  have hinj : InjOn (phiDS ε) (domDS ε) := by
    rintro p1 ⟨⟨hr1, hT1⟩, ⟨hφ1, -⟩⟩ p2 ⟨⟨hr2, hT2⟩, ⟨hφ2, -⟩⟩ heq
    change 0 < p1.1.1 at hr1; change 0 < p2.1.1 at hr2
    change 0 < p1.1.2 ^ 2 - 4 * ε at hT1; change 0 < p2.1.2 ^ 2 - 4 * ε at hT2
    have hdr : p1.1.1 = p2.1.1 := by
      have h := congr_arg (fun q => ε * (toMat4 q).det) heq
      simp only [toMat4_phiDS, Matrix.det_smul, Fintype.card_fin,
        unitDS_det hT1, unitDS_det hT2] at h
      have h' : p1.1.1 ^ 2 = p2.1.1 ^ 2 := by
        calc p1.1.1 ^ 2 = ε * (p1.1.1 ^ 2 * ε) := by rw [mul_left_comm, ← sq, hε, mul_one]
          _ = ε * (p2.1.1 ^ 2 * ε) := h
          _ = p2.1.1 ^ 2 := by rw [mul_left_comm, ← sq, hε, mul_one]
      nlinarith
    have hdT : p1.1.2 = p2.1.2 := by
      have h := congr_arg (fun q => q.1.1 + q.2.2) heq
      have e1 : (phiDS ε p1).1.1 + (phiDS ε p1).2.2 = p1.1.1 * p1.1.2 := by dsimp [phiDS]; ring
      have e2 : (phiDS ε p2).1.1 + (phiDS ε p2).2.2 = p2.1.1 * p2.1.2 := by dsimp [phiDS]; ring
      rw [e1, e2, hdr] at h; exact mul_left_cancel₀ hr2.ne' h
    have hrb : p2.1.1 * (√(p2.1.2 ^ 2 - 4 * ε) / 2) ≠ 0 :=
      mul_ne_zero hr2.ne' (half_pos (Real.sqrt_pos.mpr hT2)).ne'
    have hdz : p1.2.2 = p2.2.2 := by
      have h := congr_arg (fun q => q.1.2 - q.2.1) heq
      dsimp only [phiDS, dsCyl] at h; rw [hdr, hdT] at h
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hrb) (by linarith)
    have hsz : √(1 + p2.2.2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hdc : Real.cos p1.2.1 = Real.cos p2.2.1 := by
      have h := congr_arg (fun q => q.1.1 - q.2.2) heq
      dsimp only [phiDS, dsCyl] at h; rw [hdr, hdT, hdz] at h
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hrb) hsz) (by linarith)
    have hds : Real.sin p1.2.1 = Real.sin p2.2.1 := by
      have h := congr_arg (fun q => q.1.2 + q.2.1) heq
      dsimp only [phiDS, dsCyl] at h; rw [hdr, hdT, hdz] at h
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hrb) hsz) (by linarith)
    exact Prod.ext (Prod.ext hdr hdT) (Prod.ext (angle_Ioo_unique hφ1 hφ2 hdc hds) hdz)
  let dPhi : R4 → R4 →L[ℝ] R4 := fun p =>
    let r := p.1.1; let T := p.1.2; let φ := p.2.1; let z := p.2.2
    let s := √(T ^ 2 - 4 * ε); let β := s / 2; let dβ := T / (2 * s)
    let sz := √(1 + z ^ 2); let dsz := z / sz
    let cf := Real.cos φ; let sf := Real.sin φ
    mkCLM4
      ((T / 2 + β * sz * cf) • pr00 + (r * (1 / 2 + dβ * sz * cf)) • pr01 +
        (-(r * β * sz * sf)) • pr10 + (r * β * dsz * cf) • pr11)
      ((β * (sz * sf + z)) • pr00 + (r * dβ * (sz * sf + z)) • pr01 +
        (r * β * sz * cf) • pr10 + (r * β * (dsz * sf + 1)) • pr11)
      ((β * (sz * sf - z)) • pr00 + (r * dβ * (sz * sf - z)) • pr01 +
        (r * β * sz * cf) • pr10 + (r * β * (dsz * sf - 1)) • pr11)
      ((T / 2 - β * sz * cf) • pr00 + (r * (1 / 2 - dβ * sz * cf)) • pr01 +
        (r * β * sz * sf) • pr10 + (-(r * β * dsz * cf)) • pr11)
  have hderiv : ∀ p ∈ domDS ε, HasFDerivWithinAt (phiDS ε) (dPhi p) (domDS ε) p := by
    intro p ⟨⟨_, hT⟩, ⟨_, _⟩⟩
    change 0 < p.1.2 ^ 2 - 4 * ε at hT
    have hr_d : HasFDerivAt (fun q : R4 => q.1.1) pr00 p := pr00.hasFDerivAt
    have hT_d : HasFDerivAt (fun q : R4 => q.1.2) pr01 p := pr01.hasFDerivAt
    have hφ_d : HasFDerivAt (fun q : R4 => q.2.1) pr10 p := pr10.hasFDerivAt
    have hz_d : HasFDerivAt (fun q : R4 => q.2.2) pr11 p := pr11.hasFDerivAt
    have hs_ne : √(p.1.2 ^ 2 - 4 * ε) ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    have hsz_ne : √(1 + p.2.2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hβ_d : HasFDerivAt (fun q : R4 => √(q.1.2 ^ 2 - 4 * ε) / 2)
        ((p.1.2 / (2 * √(p.1.2 ^ 2 - 4 * ε))) • pr01) p := by
      have h1 : HasDerivAt (fun t : ℝ => √(t ^ 2 - 4 * ε) / 2)
          (p.1.2 / (2 * √(p.1.2 ^ 2 - 4 * ε))) p.1.2 :=
        ((((hasDerivAt_pow 2 p.1.2).sub_const (4 * ε)).sqrt hT.ne').div_const 2).congr_deriv
          (by field_simp [hs_ne]; ring)
      simpa only [Function.comp_def] using h1.comp_hasFDerivAt p hT_d
    have hsz_d : HasFDerivAt (fun q : R4 => √(1 + q.2.2 ^ 2))
        ((p.2.2 / √(1 + p.2.2 ^ 2)) • pr11) p := by
      have h1 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (p.2.2 / √(1 + p.2.2 ^ 2)) p.2.2 :=
        (((hasDerivAt_pow 2 p.2.2).const_add 1).sqrt (by positivity)).congr_deriv
          (by field_simp [hsz_ne]; ring)
      simpa only [Function.comp_def] using h1.comp_hasFDerivAt p hz_d
    have hc_d : HasFDerivAt (fun q : R4 => Real.cos q.2.1) ((-Real.sin p.2.1) • pr10) p := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cos p.2.1).comp_hasFDerivAt p hφ_d
    have hs_d : HasFDerivAt (fun q : R4 => Real.sin q.2.1) (Real.cos p.2.1 • pr10) p := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin p.2.1).comp_hasFDerivAt p hφ_d
    have hT2_d : HasFDerivAt (fun q : R4 => q.1.2 / 2) ((1 / 2 : ℝ) • pr01) p := by
      exact ((1 / 2 : ℝ) • pr01).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by simp [pr01]; ring)
    refine (hasFDerivAt_r4 ?_ ?_ ?_ ?_).hasFDerivWithinAt
    · exact ((hr_d.mul (hT2_d.add (hβ_d.mul (hsz_d.mul hc_d)))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hs_ne, hsz_ne];
          try ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiDS, dsCyl])
    · exact ((hr_d.mul (hβ_d.mul ((hsz_d.mul hs_d).add hz_d))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hs_ne, hsz_ne];
          try ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiDS, dsCyl])
    · exact ((hr_d.mul (hβ_d.mul ((hsz_d.mul hs_d).sub hz_d))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hs_ne, hsz_ne];
          try ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiDS, dsCyl])
    · exact ((hr_d.mul (hT2_d.sub (hβ_d.mul (hsz_d.mul hc_d)))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by
          simp [pr00, pr01, pr10, pr11]; field_simp [hs_ne, hsz_ne];
          try ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp [phiDS, dsCyl])
  have hdet_dPhi : ∀ p ∈ domDS ε, |(dPhi p).det| = p.1.1 ^ 3 * √(p.1.2 ^ 2 - 4 * ε) := by
    intro p ⟨⟨hr, hT⟩, ⟨_, _⟩⟩
    change 0 < p.1.1 at hr; change 0 < p.1.2 ^ 2 - 4 * ε at hT
    have hs_pos : 0 < √(p.1.2 ^ 2 - 4 * ε) := Real.sqrt_pos.mpr hT
    have hsz_pos : 0 < √(1 + p.2.2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : √(p.1.2 ^ 2 - 4 * ε) ^ 2 = p.1.2 ^ 2 - 4 * ε := Real.sq_sqrt hT.le
    have hsz2 : √(1 + p.2.2 ^ 2) ^ 2 = 1 + p.2.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hcs : Real.sin p.2.1 ^ 2 = 1 - Real.cos p.2.1 ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq p.2.1]
    have hval : (dPhi p).det = ε * p.1.1 ^ 3 * √(p.1.2 ^ 2 - 4 * ε) := by
      rw [det_clm_r4 (dPhi p), det_fin4]
      have hv2 : ∀ a b c d : ℝ, ![a, b, c, d] 2 = c := fun _ _ _ _ => rfl
      have hv3 : ∀ a b c d : ℝ, ![a, b, c, d] 3 = d := fun _ _ _ _ => rfl
      simp only [dPhi, mkCLM4, basisR4, pr00, pr01, pr10, pr11, Matrix.of_apply,
        ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hv2, hv3, Fin.isValue]
      generalize √(p.1.2 ^ 2 - 4 * ε) = s at hs_pos hs2 ⊢
      generalize √(1 + p.2.2 ^ 2) = sz at hsz_pos hsz2 ⊢
      generalize Real.cos p.2.1 = cf at hcs ⊢
      generalize Real.sin p.2.1 = sf at hcs ⊢
      have hs0 := hs_pos.ne'; have hsz0 := hsz_pos.ne'
      trans p.1.1 ^ 3 * s * (p.1.2 ^ 2 - s ^ 2) * (sz ^ 2 - p.2.2 ^ 2) * (cf ^ 2 + sf ^ 2) / 4
      · field_simp [hs0, hsz0]; ring
      · rw [show p.1.2 ^ 2 - s ^ 2 = 4 * ε by linarith,
            show sz ^ 2 - p.2.2 ^ 2 = 1 by linarith,
            show cf ^ 2 + sf ^ 2 = 1 by linarith]; ring
    have habs_e : |ε| = 1 := abs_eq_one_of_sq hε
    rw [hval, abs_mul, abs_mul, habs_e, one_mul,
      abs_of_pos (pow_pos hr 3), abs_of_pos hs_pos]
  have := volume_r4_isAddHaar
  rw [← Measure.restrict_congr_set hae,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm_dom hderiv hinj]
  refine setLIntegral_congr_fun hm_dom fun p ⟨⟨hr, hT⟩, ⟨hφ, hz⟩⟩ => ?_
  change 0 < p.1.1 at hr; change 0 < p.1.2 ^ 2 - 4 * ε at hT
  clear hderiv hm_dom; have hd : |(toMat4 (phiDS ε p)).det| = p.1.1 ^ 2 := by
    have habs_e : |ε| = 1 := abs_eq_one_of_sq hε
    rw [toMat4_phiDS, Matrix.det_smul, Fintype.card_fin, unitDS_det hT, abs_mul,
      abs_of_pos (sq_pos_of_pos hr), habs_e, mul_one]
  rw [hdet_dPhi p ⟨⟨hr, hT⟩, ⟨hφ, hz⟩⟩, hd, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp [hr.ne']

/-- Reduction of the elliptic chart integral of a symmetric body `K` to condition sublevels. -/
private lemma elliptic_fiber_reduction {K : Set (Fin 2 → ℝ)} (hK : IsSymmBody K)
    {sgn lam : ℝ} (hsgn : sgn ^ 2 = 1) (hlam : 1 ≤ lam) :
    (∫⁻ q in {q : R4 | 0 < (toMat4 q).det ∧
        (toMat4 q).trace ^ 2 < 4 * (toMat4 q).det ∧ sgn * q.2.1 < 0},
        ENNReal.ofReal (|(toMat4 q).det| ^ 2)⁻¹ *
          (mat4Equiv '' RsetPos K lam).indicator (fun _ => 1) q) =
      4 * ∫⁻ τ in Ioo 1 lam, ENNReal.ofReal τ⁻¹ *
        ∫⁻ T in Ioo (-2 : ℝ) 2, ENNReal.ofReal (√(4 - T ^ 2) / 2) *
          hypArea {z : ℝ × ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet K 1 τ} := by
  classical
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  obtain ⟨hmp, _⟩ := measurableSet_rsetPos_rsetNeg hK hlam0
  obtain ⟨-, hop_pos, -, -, -, -, -, hop_cont⟩ := opNorm_props hK
  have hRp_m : MeasurableSet (mat4Equiv '' RsetPos K lam) :=
    mat4Equiv.measurableEmbedding.measurableSet_image.mpr hmp
  rw [lintegral_elliptic_chart hsgn]
  have hcond_m : MeasurableSet
      {p : ℝ × (ℝ × (ℝ × ℝ)) | p.1 ∈ Ioo 1 lam ∧ p.2.1 ∈ Ioo (-2 : ℝ) 2 ∧ 0 < p.2.2.2 ∧
        opNorm K (unitEll sgn p.2.1 p.2.2) *
          opNorm K (invSL 1 (unitEll sgn p.2.1 p.2.2)) ≤ p.1 ^ 2} := by
    let U0 : Set (ℝ × (ℝ × (ℝ × ℝ))) :=
      Ioo 1 lam ×ˢ (Ioo (-2 : ℝ) 2 ×ˢ (univ ×ˢ Ioi (0 : ℝ)))
    have hU0 : MeasurableSet U0 :=
      measurableSet_Ioo.prod (measurableSet_Ioo.prod (MeasurableSet.univ.prod measurableSet_Ioi))
    let f1 : (ℝ × (ℝ × (ℝ × ℝ))) → R4 := fun p =>
      let α := sgn * √(4 - p.2.1 ^ 2) / 2
      ((p.2.1 / 2 - α * p.2.2.1 / p.2.2.2, α * (p.2.2.1 ^ 2 + p.2.2.2 ^ 2) / p.2.2.2),
       (-α / p.2.2.2, p.2.1 / 2 + α * p.2.2.1 / p.2.2.2))
    let sw : R4 → R4 := fun q => ((q.2.2, -q.1.2), (-q.2.1, q.1.1))
    have hf1m : Measurable f1 := by unfold f1; fun_prop
    have hgm : Measurable fun p : ℝ × (ℝ × (ℝ × ℝ)) =>
        opNorm K (toMat4 (f1 p)) * opNorm K (toMat4 (sw (f1 p))) :=
      (hop_cont.measurable.comp hf1m).mul
        (hop_cont.measurable.comp ((by fun_prop : Measurable sw).comp hf1m))
    have heq : {p : ℝ × (ℝ × (ℝ × ℝ)) | p.1 ∈ Ioo 1 lam ∧ p.2.1 ∈ Ioo (-2 : ℝ) 2 ∧
        0 < p.2.2.2 ∧ opNorm K (unitEll sgn p.2.1 p.2.2) *
          opNorm K (invSL 1 (unitEll sgn p.2.1 p.2.2)) ≤ p.1 ^ 2} =
        U0 ∩ {p | opNorm K (toMat4 (f1 p)) * opNorm K (toMat4 (sw (f1 p))) ≤ p.1 ^ 2} := by
      ext p
      have heA : toMat4 (f1 p) = unitEll sgn p.2.1 p.2.2 := by
        ext i j; fin_cases i <;> fin_cases j <;> (simp [toMat4, f1, unitEll, matEll]; try ring)
      have heB : toMat4 (sw (f1 p)) = invSL 1 (unitEll sgn p.2.1 p.2.2) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp [toMat4, sw, f1, invSL, adj2, unitEll, matEll]; try ring)
      simp [U0, heA, heB, and_assoc]
    rw [heq]; exact hU0.inter (measurableSet_le hgm (by fun_prop))
  let F0 : R4 → ℝ≥0∞ := fun p =>
    if p ∈ domEll then
      ENNReal.ofReal (2 / p.1.1 * (√(4 - p.1.2 ^ 2) / 2) * (p.2.2 ^ 2)⁻¹) *
        (mat4Equiv '' RsetPos K lam).indicator (fun _ => 1) (phiEll sgn p)
    else 0
  have hm_dom : MeasurableSet domEll :=
    (measurableSet_Ioi.prod measurableSet_Ioo).prod (MeasurableSet.univ.prod measurableSet_Ioi)
  have hphi_m : Measurable (phiEll sgn) := by unfold phiEll; fun_prop
  have hF0m : Measurable F0 := Measurable.piecewise hm_dom
    ((by fun_prop : Measurable _).mul ((measurable_const.indicator hRp_m).comp hphi_m))
    measurable_const
  calc (∫⁻ p in domEll, ENNReal.ofReal (2 / p.1.1 * (√(4 - p.1.2 ^ 2) / 2) * (p.2.2 ^ 2)⁻¹) *
          (mat4Equiv '' RsetPos K lam).indicator (fun _ => 1) (phiEll sgn p))
      = ∫⁻ p, F0 p := by
        rw [← lintegral_indicator hm_dom]
        exact lintegral_congr fun p => by by_cases hp : p ∈ domEll <;> simp [F0, hp]
    _ = ∫⁻ z : ℝ × ℝ, ∫⁻ T : ℝ, ∫⁻ r : ℝ, F0 ((r, T), z) := by
        rw [Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), lintegral_prod_symm _ hF0m.aemeasurable]
        exact lintegral_congr fun z => by
          rw [Measure.volume_eq_prod ℝ ℝ]
          exact lintegral_prod_symm _
            (hF0m.comp (measurable_id.prodMk measurable_const)).aemeasurable
    _ = ∫⁻ z : ℝ × ℝ, ∫⁻ T : ℝ,
          if T ∈ Ioo (-2 : ℝ) 2 ∧ 0 < z.2 then
            ENNReal.ofReal ((√(4 - T ^ 2) / 2) * (z.2 ^ 2)⁻¹) *
              (4 * ∫⁻ τ in Ioo 1 lam,
                if unitEll sgn T z ∈ condSet K 1 τ then ENNReal.ofReal τ⁻¹ else 0)
          else 0 := by
        refine lintegral_congr fun z => lintegral_congr fun T => ?_
        by_cases hTz : T ∈ Ioo (-2 : ℝ) 2 ∧ 0 < z.2
        · rw [if_pos hTz]
          let B := unitEll sgn T z
          have hBd : B.det = 1 := unitEll_det hsgn hTz.1 hTz.2
          have ha1 : 1 ≤ opNorm K B * opNorm K (invSL 1 B) := one_le_cond hK (by norm_num) hBd
          have hb0 : 0 < opNorm K B := hop_pos B (fun h => by simp [h] at hBd)
          have hrad : (∫⁻ r : ℝ, F0 ((r, T), z)) =
              ENNReal.ofReal ((√(4 - T ^ 2) / 2) * (z.2 ^ 2)⁻¹) *
                ∫⁻ r in Ioi (0 : ℝ),
                  if (opNorm K B * opNorm K (invSL 1 B) / opNorm K B) / lam ≤ r ∧
                      r ≤ lam / opNorm K B then ENNReal.ofReal (2 / r) else 0 := by
            have hfm : Measurable fun r : ℝ =>
                if (opNorm K B * opNorm K (invSL 1 B) / opNorm K B) / lam ≤ r ∧
                    r ≤ lam / opNorm K B then ENNReal.ofReal (2 / r) else 0 :=
              Measurable.ite ((isClosed_le continuous_const continuous_id).measurableSet.inter
                (isClosed_le continuous_id continuous_const).measurableSet)
                (by fun_prop) measurable_const
            rw [← lintegral_const_mul _ hfm, ← lintegral_indicator measurableSet_Ioi]
            refine lintegral_congr fun r => ?_
            by_cases hr : 0 < r
            · have hp : ((r, T), z) ∈ domEll := ⟨⟨hr, hTz.1⟩, ⟨mem_univ _, hTz.2⟩⟩
              have h4T : 0 ≤ √(4 - T ^ 2) / 2 * (z.2 ^ 2)⁻¹ := by positivity
              have hmem_iff : phiEll sgn ((r, T), z) ∈ mat4Equiv '' RsetPos K lam ↔
                  (opNorm K B * opNorm K (invSL 1 B) / opNorm K B) / lam ≤ r ∧
                    r ≤ lam / opNorm K B := by
                rw [mul_div_cancel_left₀ _ hb0.ne',
                  ← mem_rset_smul_iff hK (by norm_num) hBd hr hlam0]
                have hA : mat4Equiv.symm (phiEll sgn ((r, T), z)) = fun i j => (r • B) i j := by
                  ext i j
                  have := congr_fun (congr_fun (mat4Equiv_symm_toMat4 (phiEll sgn ((r, T), z))) i) j
                  rw [toMat4_phiEll] at this; exact this
                have hdpos : 0 < (Matrix.of (fun i j => (r • B) i j)).det := by
                  have : Matrix.of (fun i j => (r • B) i j) = r • B := by ext i j; rfl
                  rw [this, Matrix.det_smul, Fintype.card_fin, hBd, mul_one]; positivity
                exact ⟨fun ⟨A, ⟨hAR, _⟩, hAe⟩ => by
                    have : A = mat4Equiv.symm (phiEll sgn ((r, T), z)) := by
                      rw [← hAe, mat4Equiv.symm_apply_apply]
                    rwa [← hA, ← this],
                  fun hAR => ⟨_, ⟨hA.symm ▸ hAR, hA.symm ▸ hdpos⟩,
                    mat4Equiv.apply_symm_apply _⟩⟩
              simp only [F0, if_pos hp, Set.indicator_apply, mem_Ioi.mpr hr, ↓reduceIte, hmem_iff]
              split_ifs
              · rw [mul_one, ← ENNReal.ofReal_mul h4T]; congr 1; ring
              · simp
            · have hnp : ((r, T), z) ∉ domEll := fun h => hr h.1.1
              simp [F0, if_neg hnp, show r ∉ Ioi (0 : ℝ) from hr]
          rw [hrad, radial_cond_lintegral ha1 hb0 hlam]
          refine congr_arg _ (congr_arg _ (setLIntegral_congr_fun measurableSet_Ioo fun τ _ => ?_))
          have hmem : (B ∈ condSet K 1 τ) ↔ opNorm K B * opNorm K (invSL 1 B) ≤ τ ^ 2 :=
            ⟨fun h => h.2, fun h => ⟨hBd, h⟩⟩
          exact if_congr hmem.symm rfl rfl
        · rw [if_neg hTz]
          exact (lintegral_congr fun r => if_neg fun h => hTz ⟨h.1.2, h.2.2⟩).trans lintegral_zero
    _ = 4 * ∫⁻ τ in Ioo 1 lam, ENNReal.ofReal τ⁻¹ *
          ∫⁻ T in Ioo (-2 : ℝ) 2, ENNReal.ofReal (√(4 - T ^ 2) / 2) *
            hypArea {z : ℝ × ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet K 1 τ} := by
        let G : ℝ → ℝ → (ℝ × ℝ) → ℝ≥0∞ := fun τ T z =>
          if τ ∈ Ioo 1 lam ∧ T ∈ Ioo (-2 : ℝ) 2 ∧ 0 < z.2 ∧
              opNorm K (unitEll sgn T z) * opNorm K (invSL 1 (unitEll sgn T z)) ≤ τ ^ 2 then
            ENNReal.ofReal τ⁻¹ * (ENNReal.ofReal (√(4 - T ^ 2) / 2) *
              ENNReal.ofReal (z.2 ^ 2)⁻¹)
          else 0
        have hGm : Measurable (fun p : ℝ × (ℝ × (ℝ × ℝ)) => G p.1 p.2.1 p.2.2) :=
          Measurable.piecewise hcond_m (by fun_prop) measurable_const
        have hlhs : (∫⁻ z : ℝ × ℝ, ∫⁻ T : ℝ,
            if T ∈ Ioo (-2 : ℝ) 2 ∧ 0 < z.2 then
              ENNReal.ofReal (√(4 - T ^ 2) / 2 * (z.2 ^ 2)⁻¹) *
                (4 * ∫⁻ τ in Ioo 1 lam,
                  if unitEll sgn T z ∈ condSet K 1 τ then ENNReal.ofReal τ⁻¹ else 0)
            else 0) = 4 * ∫⁻ z : ℝ × ℝ, ∫⁻ T : ℝ, ∫⁻ τ : ℝ, G τ T z := by
          have hm_3 : Measurable fun z : ℝ × ℝ => ∫⁻ T : ℝ, ∫⁻ τ : ℝ, G τ T z :=
            Measurable.lintegral_prod_left (show Measurable
              (Function.uncurry fun (T : ℝ) (z : ℝ × ℝ) => ∫⁻ τ : ℝ, G τ T z) from
              Measurable.lintegral_prod_left (hGm.comp
                (by fun_prop : Measurable fun p : ℝ × (ℝ × (ℝ × ℝ)) => (p.1, (p.2.1, p.2.2)))))
          have hm_2 : ∀ z, Measurable fun T : ℝ => ∫⁻ τ : ℝ, G τ T z := fun z =>
            Measurable.lintegral_prod_left (hGm.comp
              (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, (p.2, z))))
          rw [← lintegral_const_mul _ hm_3]
          refine lintegral_congr fun z => ?_
          rw [← lintegral_const_mul _ (hm_2 z)]
          refine lintegral_congr fun T => ?_
          by_cases hTz : T ∈ Ioo (-2 : ℝ) 2 ∧ 0 < z.2
          · have hBd : (unitEll sgn T z).det = 1 := unitEll_det hsgn hTz.1 hTz.2
            have hm1 : Measurable fun τ : ℝ => G τ T z :=
              hGm.comp (by fun_prop : Measurable fun τ : ℝ => (τ, (T, z)))
            rw [if_pos hTz, mul_left_comm _ 4]; congr 1
            rw [← lintegral_indicator measurableSet_Ioo,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun τ => ?_
            by_cases hτ : τ ∈ Ioo 1 lam
            · rw [Set.indicator_apply, if_pos hτ]; dsimp only [G]
              by_cases hc : opNorm K (unitEll sgn T z) * opNorm K (invSL 1 (unitEll sgn T z)) ≤
                τ ^ 2
              · have hm : unitEll sgn T z ∈ condSet K 1 τ := ⟨hBd, hc⟩
                rw [if_pos hm, if_pos ⟨hτ, hTz.1, hTz.2, hc⟩,
                  ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal τ⁻¹), mul_assoc]
              · have hm : unitEll sgn T z ∉ condSet K 1 τ := fun h => hc h.2
                rw [if_neg hm, if_neg fun h => hc h.2.2.2, mul_zero]
            · rw [Set.indicator_apply, if_neg hτ, mul_zero]; dsimp only [G]
              exact (if_neg fun h => hτ h.1).symm
          · rw [if_neg hTz]; symm; rw [mul_eq_zero]; right
            exact (lintegral_congr fun τ => if_neg fun h => hTz ⟨h.2.1,
              h.2.2.1⟩).trans lintegral_zero
        rw [hlhs]; congr 1
        have hswap1 : (∫⁻ z : ℝ × ℝ, ∫⁻ T : ℝ, ∫⁻ τ : ℝ, G τ T z) =
            ∫⁻ z : ℝ × ℝ, ∫⁻ τ : ℝ, ∫⁻ T : ℝ, G τ T z :=
          lintegral_congr fun z => lintegral_lintegral_swap
            (hGm.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.2, (p.1, z)))).aemeasurable
        have hswap2 : (∫⁻ z : ℝ × ℝ, ∫⁻ τ : ℝ, ∫⁻ T : ℝ, G τ T z) =
            ∫⁻ τ : ℝ, ∫⁻ z : ℝ × ℝ, ∫⁻ T : ℝ, G τ T z :=
          lintegral_lintegral_swap (show Measurable
            (Function.uncurry fun (z : ℝ × ℝ) (τ : ℝ) => ∫⁻ T : ℝ, G τ T z) from
            Measurable.lintegral_prod_left (hGm.comp
              (by fun_prop : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => (p.2.2, (p.1,
                p.2.1))))).aemeasurable
        have hswap3 : (∫⁻ τ : ℝ, ∫⁻ z : ℝ × ℝ, ∫⁻ T : ℝ, G τ T z) =
            ∫⁻ τ : ℝ, ∫⁻ T : ℝ, ∫⁻ z : ℝ × ℝ, G τ T z :=
          lintegral_congr fun τ => lintegral_lintegral_swap
            (hGm.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => (τ, (p.2,
              p.1)))).aemeasurable
        rw [hswap1, hswap2, hswap3, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun τ => ?_
        by_cases hτ : τ ∈ Ioo 1 lam
        · simp only [Set.indicator_apply, if_pos hτ]
          symm;
          rw [← lintegral_indicator measurableSet_Ioo,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; symm
          refine lintegral_congr fun T => ?_
          by_cases hT : T ∈ Ioo (-2 : ℝ) 2
          · simp only [Set.indicator_apply, if_pos hT]
            have hm_z : MeasurableSet
                {z : ℝ × ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet K 1 τ} := by
              have hm0 := (by fun_prop : Measurable fun z : ℝ × ℝ => (τ, (T, z))) hcond_m
              convert hm0 using 1; ext z
              exact ⟨fun h => ⟨hτ, hT, h.1, h.2.2⟩,
                fun h => ⟨h.2.2.1, unitEll_det hsgn hT h.2.2.1, h.2.2.2⟩⟩
            dsimp only [hypArea]
            symm; rw [← lintegral_indicator hm_z,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; symm
            refine lintegral_congr fun z => ?_
            dsimp only [G]
            by_cases hz : z ∈ {w : ℝ × ℝ | 0 < w.2 ∧ unitEll sgn T w ∈ condSet K 1 τ}
            · rw [if_pos ⟨hτ, hT, hz.1, hz.2.2⟩, Set.indicator_of_mem hz]
            · rw [if_neg fun h => hz ⟨h.2.2.1, unitEll_det hsgn hT h.2.2.1, h.2.2.2⟩,
                Set.indicator_of_notMem hz, mul_zero, mul_zero]
          · simp only [Set.indicator_apply, if_neg hT, mul_zero]
            exact (lintegral_congr fun z => if_neg fun h => hT h.2.1).trans lintegral_zero
        · simp only [Set.indicator_apply, if_neg hτ]
          refine (lintegral_congr fun T => ?_).trans lintegral_zero
          exact (lintegral_congr fun z => if_neg fun h => hτ h.1).trans lintegral_zero

/-- Reduction of the de Sitter chart integral (`ε ∈ {1, -1}`) to condition sublevels. -/
private lemma deSitter_fiber_reduction {K : Set (Fin 2 → ℝ)} (hK : IsSymmBody K)
    {ε lam : ℝ} (hε : ε ^ 2 = 1) (hlam : 1 ≤ lam) :
    let Rε := if 0 < ε then RsetPos K lam else RsetNeg K lam
    (∫⁻ q in {q : R4 | 0 < ε * (toMat4 q).det ∧ 4 * (toMat4 q).det < (toMat4 q).trace ^ 2},
        ENNReal.ofReal (|(toMat4 q).det| ^ 2)⁻¹ *
          (mat4Equiv '' Rε).indicator (fun _ => 1) q) =
      4 * ∫⁻ τ in Ioo 1 lam, ENNReal.ofReal τ⁻¹ *
        ∫⁻ T in {T : ℝ | 0 < T ^ 2 - 4 * ε}, ENNReal.ofReal (√(T ^ 2 - 4 * ε) / 2) *
          volume {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS ε T q ∈ condSet K ε τ} := by
  classical
  intro Rε
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  obtain ⟨hmp, hmn⟩ := measurableSet_rsetPos_rsetNeg hK hlam0
  obtain ⟨-, hop_pos, -, -, -, -, -, hop_cont⟩ := opNorm_props hK
  have hRε_m : MeasurableSet (mat4Equiv '' Rε) :=
    mat4Equiv.measurableEmbedding.measurableSet_image.mpr
      (by dsimp [Rε]; exact if h : 0 < ε then (if_pos h).symm ▸ hmp else (if_neg h).symm ▸ hmn)
  have hRε_eq : Rε = {A ∈ Rset K lam | 0 < ε * (Matrix.of A).det} := by
    rcases sq_eq_one_iff.mp hε with rfl | rfl
    · ext A; simp [Rε, RsetPos]
    · ext A; simp [Rε, RsetNeg, show ¬(0 : ℝ) < -1 by norm_num]
  rw [lintegral_deSitter_chart hε]
  have hm_T : MeasurableSet {T : ℝ | 0 < T ^ 2 - 4 * ε} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hcond_m : MeasurableSet
      {p : ℝ × (ℝ × (ℝ × ℝ)) | p.1 ∈ Ioo 1 lam ∧ 0 < p.2.1 ^ 2 - 4 * ε ∧
        p.2.2.1 ∈ Ioo 0 (2 * π) ∧
        opNorm K (unitDS ε p.2.1 p.2.2) *
          opNorm K (invSL ε (unitDS ε p.2.1 p.2.2)) ≤ p.1 ^ 2} := by
    let U0 : Set (ℝ × (ℝ × (ℝ × ℝ))) :=
      Ioo 1 lam ×ˢ ({T : ℝ | 0 < T ^ 2 - 4 * ε} ×ˢ (Ioo 0 (2 * π) ×ˢ univ))
    have hU0 : MeasurableSet U0 :=
      measurableSet_Ioo.prod (hm_T.prod (measurableSet_Ioo.prod MeasurableSet.univ))
    let f1 : (ℝ × (ℝ × (ℝ × ℝ))) → R4 := fun p =>
      let β := √(p.2.1 ^ 2 - 4 * ε) / 2; let w := dsCyl p.2.2
      ((p.2.1 / 2 + β * w.1, β * (w.2.1 + w.2.2)),
       (β * (w.2.1 - w.2.2), p.2.1 / 2 - β * w.1))
    let sw : R4 → R4 := fun q => ((ε * q.2.2, ε * -q.1.2), (ε * -q.2.1, ε * q.1.1))
    have hf1m : Measurable f1 := by unfold f1 dsCyl; fun_prop
    have hgm : Measurable fun p : ℝ × (ℝ × (ℝ × ℝ)) =>
        opNorm K (toMat4 (f1 p)) * opNorm K (toMat4 (sw (f1 p))) :=
      (hop_cont.measurable.comp hf1m).mul
        (hop_cont.measurable.comp ((by fun_prop : Measurable sw).comp hf1m))
    have heq : {p : ℝ × (ℝ × (ℝ × ℝ)) | p.1 ∈ Ioo 1 lam ∧ 0 < p.2.1 ^ 2 - 4 * ε ∧
        p.2.2.1 ∈ Ioo 0 (2 * π) ∧ opNorm K (unitDS ε p.2.1 p.2.2) *
          opNorm K (invSL ε (unitDS ε p.2.1 p.2.2)) ≤ p.1 ^ 2} =
        U0 ∩ {p | opNorm K (toMat4 (f1 p)) * opNorm K (toMat4 (sw (f1 p))) ≤ p.1 ^ 2} := by
      ext p
      have heA : toMat4 (f1 p) = unitDS ε p.2.1 p.2.2 := by
        ext i j; fin_cases i <;> fin_cases j <;> (simp [toMat4, f1, unitDS, matDS]; try ring)
      have heB : toMat4 (sw (f1 p)) = invSL ε (unitDS ε p.2.1 p.2.2) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp only [Fin.zero_eta, Fin.mk_one];
            dsimp [toMat4, sw, f1, invSL, adj2, unitDS, matDS, Matrix.one_apply]; ring)
      simp [U0, heA, heB, and_assoc]
    rw [heq]; exact hU0.inter (measurableSet_le hgm (by fun_prop))
  have hm_dom : MeasurableSet (domDS ε) :=
    (measurableSet_Ioi.prod hm_T).prod (measurableSet_Ioo.prod MeasurableSet.univ)
  let F0 : R4 → ℝ≥0∞ := fun p =>
    if p ∈ domDS ε then
      ENNReal.ofReal (2 / p.1.1 * (√(p.1.2 ^ 2 - 4 * ε) / 2)) *
        (mat4Equiv '' Rε).indicator (fun _ => 1) (phiDS ε p)
    else 0
  have hphi_m : Measurable (phiDS ε) := by unfold phiDS dsCyl; fun_prop
  have hF0m : Measurable F0 := Measurable.piecewise hm_dom
    ((by fun_prop : Measurable _).mul ((measurable_const.indicator hRε_m).comp hphi_m))
    measurable_const
  calc (∫⁻ p in domDS ε, ENNReal.ofReal (2 / p.1.1 * (√(p.1.2 ^ 2 - 4 * ε) / 2)) *
          (mat4Equiv '' Rε).indicator (fun _ => 1) (phiDS ε p))
      = ∫⁻ p, F0 p := by
        rw [← lintegral_indicator hm_dom]
        exact lintegral_congr fun p => by by_cases hp : p ∈ domDS ε <;> simp [F0, hp]
    _ = ∫⁻ q : ℝ × ℝ, ∫⁻ T : ℝ, ∫⁻ r : ℝ, F0 ((r, T), q) := by
        rw [Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), lintegral_prod_symm _ hF0m.aemeasurable]
        exact lintegral_congr fun q => by
          rw [Measure.volume_eq_prod ℝ ℝ]
          exact lintegral_prod_symm _
            (hF0m.comp (measurable_id.prodMk measurable_const)).aemeasurable
    _ = ∫⁻ q : ℝ × ℝ, ∫⁻ T : ℝ,
          if 0 < T ^ 2 - 4 * ε ∧ q.1 ∈ Ioo 0 (2 * π) then
            ENNReal.ofReal (√(T ^ 2 - 4 * ε) / 2) *
              (4 * ∫⁻ τ in Ioo 1 lam,
                if unitDS ε T q ∈ condSet K ε τ then ENNReal.ofReal τ⁻¹ else 0)
          else 0 := by
        refine lintegral_congr fun q => lintegral_congr fun T => ?_
        by_cases hTq : 0 < T ^ 2 - 4 * ε ∧ q.1 ∈ Ioo 0 (2 * π)
        · rw [if_pos hTq]
          let B := unitDS ε T q
          have hBd : B.det = ε := unitDS_det hTq.1 q
          have ha1 : 1 ≤ opNorm K B * opNorm K (invSL ε B) := one_le_cond hK hε hBd
          have hb0 : 0 < opNorm K B := hop_pos B
            (fun h => by rw [h, Matrix.det_zero] at hBd; rw [← hBd] at hε; norm_num at hε)
          have hrad : (∫⁻ r : ℝ, F0 ((r, T), q)) =
              ENNReal.ofReal (√(T ^ 2 - 4 * ε) / 2) *
                ∫⁻ r in Ioi (0 : ℝ),
                  if (opNorm K B * opNorm K (invSL ε B) / opNorm K B) / lam ≤ r ∧
                      r ≤ lam / opNorm K B then ENNReal.ofReal (2 / r) else 0 := by
            have hfm : Measurable fun r : ℝ =>
                if (opNorm K B * opNorm K (invSL ε B) / opNorm K B) / lam ≤ r ∧
                    r ≤ lam / opNorm K B then ENNReal.ofReal (2 / r) else 0 :=
              Measurable.ite ((isClosed_le continuous_const continuous_id).measurableSet.inter
                (isClosed_le continuous_id continuous_const).measurableSet)
                (by fun_prop) measurable_const
            rw [← lintegral_const_mul _ hfm, ← lintegral_indicator measurableSet_Ioi]
            refine lintegral_congr fun r => ?_
            by_cases hr : 0 < r
            · have hp : ((r, T), q) ∈ domDS ε := ⟨⟨hr, hTq.1⟩, ⟨hTq.2, mem_univ _⟩⟩
              have hmem_iff : phiDS ε ((r, T), q) ∈ mat4Equiv '' Rε ↔
                  (opNorm K B * opNorm K (invSL ε B) / opNorm K B) / lam ≤ r ∧
                    r ≤ lam / opNorm K B := by
                rw [mul_div_cancel_left₀ _ hb0.ne',
                  ← mem_rset_smul_iff hK hε hBd hr hlam0, hRε_eq]
                have hA : mat4Equiv.symm (phiDS ε ((r, T), q)) = fun i j => (r • B) i j := by
                  ext i j
                  have := congr_fun (congr_fun (mat4Equiv_symm_toMat4 (phiDS ε ((r, T), q))) i) j
                  rw [toMat4_phiDS] at this; exact this
                have hdpos : 0 < ε * (Matrix.of (fun i j => (r • B) i j)).det := by
                  have : Matrix.of (fun i j => (r • B) i j) = r • B := by ext i j; rfl
                  rw [this, Matrix.det_smul, Fintype.card_fin, hBd, mul_left_comm, ← sq, hε,
                    mul_one]; positivity
                exact ⟨fun ⟨A, ⟨hAR, _⟩, hAe⟩ => by
                    have : A = mat4Equiv.symm (phiDS ε ((r, T), q)) := by
                      rw [← hAe, mat4Equiv.symm_apply_apply]
                    rwa [← hA, ← this],
                  fun hAR => ⟨_, ⟨hA.symm ▸ hAR, hA.symm ▸ hdpos⟩,
                    mat4Equiv.apply_symm_apply _⟩⟩
              simp only [F0, if_pos hp, Set.indicator_apply, mem_Ioi.mpr hr, ↓reduceIte, hmem_iff]
              split_ifs
              · rw [mul_one, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
              · simp
            · have hnp : ((r, T), q) ∉ domDS ε := fun h => hr h.1.1
              simp [F0, if_neg hnp, show r ∉ Ioi (0 : ℝ) from hr]
          rw [hrad, radial_cond_lintegral ha1 hb0 hlam]
          refine congr_arg _ (congr_arg _ (setLIntegral_congr_fun measurableSet_Ioo fun τ _ => ?_))
          have hmem : (B ∈ condSet K ε τ) ↔ opNorm K B * opNorm K (invSL ε B) ≤ τ ^ 2 :=
            ⟨fun h => h.2, fun h => ⟨hBd, h⟩⟩
          exact if_congr hmem.symm rfl rfl
        · rw [if_neg hTq]
          exact (lintegral_congr fun r => if_neg fun h => hTq ⟨h.1.2, h.2.1⟩).trans lintegral_zero
    _ = 4 * ∫⁻ τ in Ioo 1 lam, ENNReal.ofReal τ⁻¹ *
          ∫⁻ T in {T : ℝ | 0 < T ^ 2 - 4 * ε}, ENNReal.ofReal (√(T ^ 2 - 4 * ε) / 2) *
            volume {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS ε T q ∈ condSet K ε τ} := by
        let G : ℝ → ℝ → (ℝ × ℝ) → ℝ≥0∞ := fun τ T q =>
          if τ ∈ Ioo 1 lam ∧ 0 < T ^ 2 - 4 * ε ∧ q.1 ∈ Ioo 0 (2 * π) ∧
              opNorm K (unitDS ε T q) * opNorm K (invSL ε (unitDS ε T q)) ≤ τ ^ 2 then
            ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (√(T ^ 2 - 4 * ε) / 2)
          else 0
        have hGm : Measurable (fun p : ℝ × (ℝ × (ℝ × ℝ)) => G p.1 p.2.1 p.2.2) :=
          Measurable.piecewise hcond_m (by fun_prop) measurable_const
        have hlhs : (∫⁻ q : ℝ × ℝ, ∫⁻ T : ℝ,
            if 0 < T ^ 2 - 4 * ε ∧ q.1 ∈ Ioo 0 (2 * π) then
              ENNReal.ofReal (√(T ^ 2 - 4 * ε) / 2) *
                (4 * ∫⁻ τ in Ioo 1 lam,
                  if unitDS ε T q ∈ condSet K ε τ then ENNReal.ofReal τ⁻¹ else 0)
            else 0) = 4 * ∫⁻ q : ℝ × ℝ, ∫⁻ T : ℝ, ∫⁻ τ : ℝ, G τ T q := by
          have hm_3 : Measurable fun q : ℝ × ℝ => ∫⁻ T : ℝ, ∫⁻ τ : ℝ, G τ T q :=
            Measurable.lintegral_prod_left (show Measurable
              (Function.uncurry fun (T : ℝ) (q : ℝ × ℝ) => ∫⁻ τ : ℝ, G τ T q) from
              Measurable.lintegral_prod_left (hGm.comp
                (by fun_prop : Measurable fun p : ℝ × (ℝ × (ℝ × ℝ)) => (p.1, (p.2.1, p.2.2)))))
          have hm_2 : ∀ q, Measurable fun T : ℝ => ∫⁻ τ : ℝ, G τ T q := fun q =>
            Measurable.lintegral_prod_left (hGm.comp
              (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, (p.2, q))))
          rw [← lintegral_const_mul _ hm_3]
          refine lintegral_congr fun q => ?_
          rw [← lintegral_const_mul _ (hm_2 q)]
          refine lintegral_congr fun T => ?_
          by_cases hTq : 0 < T ^ 2 - 4 * ε ∧ q.1 ∈ Ioo 0 (2 * π)
          · have hBd : (unitDS ε T q).det = ε := unitDS_det hTq.1 q
            have hm1 : Measurable fun τ : ℝ => G τ T q :=
              hGm.comp (by fun_prop : Measurable fun τ : ℝ => (τ, (T, q)))
            rw [if_pos hTq, mul_left_comm _ 4]; congr 1
            rw [← lintegral_indicator measurableSet_Ioo,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun τ => ?_
            by_cases hτ : τ ∈ Ioo 1 lam
            · rw [Set.indicator_apply, if_pos hτ]; dsimp only [G]
              by_cases hc : opNorm K (unitDS ε T q) * opNorm K (invSL ε (unitDS ε T q)) ≤ τ ^ 2
              · have hm : unitDS ε T q ∈ condSet K ε τ := ⟨hBd, hc⟩
                rw [if_pos hm, if_pos ⟨hτ, hTq.1, hTq.2, hc⟩, mul_comm]
              · have hm : unitDS ε T q ∉ condSet K ε τ := fun h => hc h.2
                rw [if_neg hm, if_neg fun h => hc h.2.2.2, mul_zero]
            · rw [Set.indicator_apply, if_neg hτ, mul_zero]; dsimp only [G]
              exact (if_neg fun h => hτ h.1).symm
          · rw [if_neg hTq]; symm; rw [mul_eq_zero]; right
            exact (lintegral_congr fun τ => if_neg fun h => hTq ⟨h.2.1,
              h.2.2.1⟩).trans lintegral_zero
        rw [hlhs]; congr 1
        have hswap1 : (∫⁻ q : ℝ × ℝ, ∫⁻ T : ℝ, ∫⁻ τ : ℝ, G τ T q) =
            ∫⁻ q : ℝ × ℝ, ∫⁻ τ : ℝ, ∫⁻ T : ℝ, G τ T q :=
          lintegral_congr fun q => lintegral_lintegral_swap
            (hGm.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.2, (p.1, q)))).aemeasurable
        have hswap2 : (∫⁻ q : ℝ × ℝ, ∫⁻ τ : ℝ, ∫⁻ T : ℝ, G τ T q) =
            ∫⁻ τ : ℝ, ∫⁻ q : ℝ × ℝ, ∫⁻ T : ℝ, G τ T q :=
          lintegral_lintegral_swap (show Measurable
            (Function.uncurry fun (q : ℝ × ℝ) (τ : ℝ) => ∫⁻ T : ℝ, G τ T q) from
            Measurable.lintegral_prod_left (hGm.comp
              (by fun_prop : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) => (p.2.2, (p.1,
                p.2.1))))).aemeasurable
        have hswap3 : (∫⁻ τ : ℝ, ∫⁻ q : ℝ × ℝ, ∫⁻ T : ℝ, G τ T q) =
            ∫⁻ τ : ℝ, ∫⁻ T : ℝ, ∫⁻ q : ℝ × ℝ, G τ T q :=
          lintegral_congr fun τ => lintegral_lintegral_swap
            (hGm.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => (τ, (p.2,
              p.1)))).aemeasurable
        rw [hswap1, hswap2, hswap3, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun τ => ?_
        by_cases hτ : τ ∈ Ioo 1 lam
        · simp only [Set.indicator_apply, if_pos hτ]
          symm; rw [← lintegral_indicator hm_T, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top];
          symm
          refine lintegral_congr fun T => ?_
          by_cases hT : 0 < T ^ 2 - 4 * ε
          · simp only [Set.indicator_apply, show T ∈ {T : ℝ | 0 < T ^ 2 - 4 * ε} from hT,
              ↓reduceIte]
            have hm_q : MeasurableSet
                {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS ε T q ∈ condSet K ε τ} := by
              have hm0 := (by fun_prop : Measurable fun q : ℝ × ℝ => (τ, (T, q))) hcond_m
              convert hm0 using 1; ext q
              exact ⟨fun h => ⟨hτ, hT, h.1, h.2.2⟩,
                fun h => ⟨h.2.2.1, unitDS_det hT q, h.2.2.2⟩⟩
            symm; rw [← lintegral_indicator_one hm_q,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; symm
            refine lintegral_congr fun q => ?_
            dsimp only [G]
            by_cases hq : q ∈ {w : ℝ × ℝ | w.1 ∈ Ioo 0 (2 * π) ∧ unitDS ε T w ∈ condSet K ε τ}
            · rw [if_pos ⟨hτ, hT, hq.1, hq.2.2⟩, Set.indicator_of_mem hq, Pi.one_apply, mul_one]
            · rw [if_neg fun h => hq ⟨h.2.2.1, unitDS_det hT q, h.2.2.2⟩,
                Set.indicator_of_notMem hq, mul_zero, mul_zero]
          · simp only [Set.indicator_apply, show T ∉ {T : ℝ | 0 < T ^ 2 - 4 * ε} from hT,
              ↓reduceIte, mul_zero]
            exact (lintegral_congr fun q => if_neg fun h => hT h.2.1).trans lintegral_zero
        · simp only [Set.indicator_apply, if_neg hτ]
          refine (lintegral_congr fun T => ?_).trans lintegral_zero
          exact (lintegral_congr fun q => if_neg fun h => hτ h.1).trans lintegral_zero

/-- Disintegration of `ρ⁺(K, λ)` into two elliptic sheets and one hyperbolic de Sitter sheet. -/
private lemma rhoPos_disintegration {K : Set (Fin 2 → ℝ)} (hK : IsSymmBody K)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    rhoPos K lam =
      (4 * ∫⁻ τ in Ioo 1 lam, ENNReal.ofReal τ⁻¹ *
        ∫⁻ T in Ioo (-2 : ℝ) 2, ENNReal.ofReal (√(4 - T ^ 2) / 2) *
          hypArea {z : ℝ × ℝ | 0 < z.2 ∧ unitEll 1 T z ∈ condSet K 1 τ}) +
      (4 * ∫⁻ τ in Ioo 1 lam, ENNReal.ofReal τ⁻¹ *
        ∫⁻ T in Ioo (-2 : ℝ) 2, ENNReal.ofReal (√(4 - T ^ 2) / 2) *
          hypArea {z : ℝ × ℝ | 0 < z.2 ∧ unitEll (-1) T z ∈ condSet K 1 τ}) +
      (4 * ∫⁻ τ in Ioo 1 lam, ENNReal.ofReal τ⁻¹ *
        ∫⁻ T in {T : ℝ | 0 < T ^ 2 - 4 * (1 : ℝ)}, ENNReal.ofReal (√(T ^ 2 - 4 * 1) / 2) *
          volume {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS 1 T q ∈ condSet K 1 τ}) := by
  let g : R4 → ℝ≥0∞ := fun q => ENNReal.ofReal (|(toMat4 q).det| ^ 2)⁻¹ *
    (mat4Equiv '' RsetPos K lam).indicator (fun _ => 1) q
  have hbase : rhoPos K lam = ∫⁻ q in {q : R4 | 0 < (toMat4 q).det}, g q := by
    have hmp := (measurableSet_rsetPos_rsetNeg hK (lt_of_lt_of_le zero_lt_one hlam)).1
    have hRp_m := mat4Equiv.measurableEmbedding.measurableSet_image.mpr hmp
    have h1 := volume_preserving_mat4Equiv.setLIntegral_comp_emb
      mat4Equiv.measurableEmbedding (fun q : R4 => ENNReal.ofReal (|(toMat4 q).det| ^ 2)⁻¹)
      (RsetPos K lam)
    have h1' : rhoPos K lam =
        ∫⁻ q in mat4Equiv '' RsetPos K lam, ENNReal.ofReal (|(toMat4 q).det| ^ 2)⁻¹ := by
      rw [← h1]; exact setLIntegral_congr_fun hmp fun A _ => by
        simp only [toMat4_mat4Equiv]
    rw [h1']
    have hsub : mat4Equiv '' RsetPos K lam ⊆ {q : R4 | 0 < (toMat4 q).det} := by
      rintro _ ⟨A, ⟨-, hd⟩, rfl⟩; simpa [toMat4_mat4Equiv] using hd
    have hm_pos : MeasurableSet {q : R4 | 0 < (toMat4 q).det} :=
      (isOpen_lt continuous_const (by
        simp only [toMat4, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        fun_prop)).measurableSet
    rw [← lintegral_indicator hm_pos, ← lintegral_indicator hRp_m]
    refine lintegral_congr fun q => ?_
    classical
    by_cases hq : q ∈ mat4Equiv '' RsetPos K lam
    · rw [Set.indicator_apply, if_pos hq, Set.indicator_apply, if_pos (hsub hq)]
      dsimp only [g]; rw [Set.indicator_apply, if_pos hq, mul_one]
    · rw [Set.indicator_apply, if_neg hq]; dsimp only [g]
      by_cases h2 : q ∈ {q : R4 | 0 < (toMat4 q).det}
      · rw [Set.indicator_apply, if_pos h2, Set.indicator_apply, if_neg hq, mul_zero]
      · rw [Set.indicator_apply, if_neg h2]
  let E1 : Set R4 := {q | 0 < (toMat4 q).det ∧ (toMat4 q).trace ^ 2 < 4 * (toMat4 q).det ∧
    (1 : ℝ) * q.2.1 < 0}
  let E2 : Set R4 := {q | 0 < (toMat4 q).det ∧ (toMat4 q).trace ^ 2 < 4 * (toMat4 q).det ∧
    (-1 : ℝ) * q.2.1 < 0}
  let E3 : Set R4 := {q | 0 < (1 : ℝ) * (toMat4 q).det ∧
    4 * (toMat4 q).det < (toMat4 q).trace ^ 2}
  have hdet_c : Continuous fun q : R4 => (toMat4 q).det := by
    simp only [toMat4, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop
  have htr_c : Continuous fun q : R4 => (toMat4 q).trace := by
    simp only [toMat4, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop
  have hm2 : MeasurableSet E2 := ((isOpen_lt continuous_const hdet_c).inter
    ((isOpen_lt (htr_c.pow 2) (continuous_const.mul hdet_c)).inter
     (isOpen_lt (by fun_prop : Continuous fun q : R4 => (-1 : ℝ) * q.2.1)
       continuous_const))).measurableSet
  have hm3 : MeasurableSet E3 :=
    ((isOpen_lt continuous_const (continuous_const.mul hdet_c)).inter
     (isOpen_lt (continuous_const.mul hdet_c) (htr_c.pow 2))).measurableSet
  have hd12 : Disjoint E1 E2 := Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2.2, h2.2.2]
  have hd123 : Disjoint (E1 ∪ E2) E3 := Set.disjoint_left.mpr fun _ h12 h3 => by
    rcases h12 with h | h <;> linarith [h.2.1, h3.2]
  have hae : ((E1 ∪ E2) ∪ E3 : Set R4) =ᵐ[volume] {q : R4 | 0 < (toMat4 q).det} := by
    have hsub : (E1 ∪ E2) ∪ E3 ⊆ {q : R4 | 0 < (toMat4 q).det} := by
      rintro q ((h | h) | h)
      · exact h.1
      · exact h.1
      · simpa using h.1
    have hdiff : {q : R4 | 0 < (toMat4 q).det} \ ((E1 ∪ E2) ∪ E3) ⊆
        {q : R4 | q.2.1 = 0} ∪
        {q : R4 | (q.1.1 + q.2.2) ^ 2 = 4 * (q.1.1 * q.2.2 - q.1.2 * q.2.1)} := by
      intro q ⟨hd, hnot⟩
      rcases lt_trichotomy ((toMat4 q).trace ^ 2) (4 * (toMat4 q).det) with hlt | heq | hgt
      · rcases lt_trichotomy q.2.1 0 with hn | h0 | hp
        · exfalso; exact hnot (Or.inl (Or.inl ⟨hd, hlt, by linarith⟩))
        · exact Or.inl h0
        · exfalso; exact hnot (Or.inl (Or.inr ⟨hd, hlt, by linarith⟩))
      · exact Or.inr (by simpa [toMat4, Matrix.trace_fin_two, Matrix.det_fin_two] using heq)
      · have hd' : 0 < (1 : ℝ) * (toMat4 q).det := by rw [one_mul]; exact hd
        exact False.elim (hnot (Or.inr ⟨hd', hgt⟩))
    have hnull := measure_mono_null hdiff
      (measure_union_null r4_boundary_null.1 r4_boundary_null.2.2)
    have hcompl : ∀ᵐ q ∂volume, q ∉ {q : R4 | 0 < (toMat4 q).det} \ ((E1 ∪ E2) ∪ E3) :=
      ae_iff.mpr (by
        have heq : {q : R4 | ¬q ∉ {q | 0 < (toMat4 q).det} \ ((E1 ∪ E2) ∪ E3)} =
            {q | 0 < (toMat4 q).det} \ ((E1 ∪ E2) ∪ E3) :=
          Set.ext fun x => ⟨Classical.not_not.mp, fun h hn => hn h⟩
        rw [heq]; exact hnull)
    filter_upwards [hcompl] with q hq
    exact propext ⟨fun h => hsub h, fun h => by_contra fun hn => hq ⟨h, hn⟩⟩
  rw [hbase, ← Measure.restrict_congr_set hae, lintegral_union hm3 hd123,
    lintegral_union hm2 hd12,
    elliptic_fiber_reduction hK (by norm_num) hlam,
    elliptic_fiber_reduction hK (by norm_num) hlam]
  congr 1
  have h3 := deSitter_fiber_reduction hK (ε := 1) (by norm_num) hlam
  simp only [if_pos (zero_lt_one' ℝ)] at h3; exact h3

/-- Disintegration of `ρ⁻(K, λ)` into reflection de Sitter trace fibers. -/
private lemma rhoNeg_disintegration {K : Set (Fin 2 → ℝ)} (hK : IsSymmBody K)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    rhoNeg K lam =
      4 * ∫⁻ τ in Ioo 1 lam, ENNReal.ofReal τ⁻¹ *
        ∫⁻ T in {T : ℝ | 0 < T ^ 2 - 4 * (-1 : ℝ)},
          ENNReal.ofReal (√(T ^ 2 - 4 * (-1)) / 2) *
            volume {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧
              unitDS (-1) T q ∈ condSet K (-1) τ} := by
  have hmp := (measurableSet_rsetPos_rsetNeg hK (lt_of_lt_of_le zero_lt_one hlam)).2
  have hRn_m := mat4Equiv.measurableEmbedding.measurableSet_image.mpr hmp
  have h1 := volume_preserving_mat4Equiv.setLIntegral_comp_emb
    mat4Equiv.measurableEmbedding (fun q : R4 => ENNReal.ofReal (|(toMat4 q).det| ^ 2)⁻¹)
    (RsetNeg K lam)
  have h1' : rhoNeg K lam =
      ∫⁻ q in mat4Equiv '' RsetNeg K lam, ENNReal.ofReal (|(toMat4 q).det| ^ 2)⁻¹ := by
    rw [← h1]; exact setLIntegral_congr_fun hmp fun A _ => by
      simp only [toMat4_mat4Equiv]
  have hU : {q : R4 | 0 < (-1 : ℝ) * (toMat4 q).det ∧
      4 * (toMat4 q).det < (toMat4 q).trace ^ 2} = {q : R4 | (toMat4 q).det < 0} := by
    ext q; exact ⟨fun h => by
        have h0 : 0 < (-1 : ℝ) * (toMat4 q).det := h.1; rw [neg_one_mul, neg_pos] at h0; exact h0,
      fun (h : (toMat4 q).det < 0) => ⟨by linarith, by nlinarith [sq_nonneg (toMat4 q).trace]⟩⟩
  have hbase : rhoNeg K lam = ∫⁻ q in {q : R4 | 0 < (-1 : ℝ) * (toMat4 q).det ∧
      4 * (toMat4 q).det < (toMat4 q).trace ^ 2},
      ENNReal.ofReal (|(toMat4 q).det| ^ 2)⁻¹ *
        (mat4Equiv '' RsetNeg K lam).indicator (fun _ => 1) q := by
    rw [h1', hU]
    have hsub : mat4Equiv '' RsetNeg K lam ⊆ {q : R4 | (toMat4 q).det < 0} := by
      rintro _ ⟨A, ⟨-, hd⟩, rfl⟩; simpa [toMat4_mat4Equiv] using hd
    have hm_neg : MeasurableSet {q : R4 | (toMat4 q).det < 0} :=
      (isOpen_lt (by
        simp only [toMat4, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        fun_prop) continuous_const).measurableSet
    rw [← lintegral_indicator hm_neg, ← lintegral_indicator hRn_m]
    refine lintegral_congr fun q => ?_
    classical
    by_cases hq : q ∈ mat4Equiv '' RsetNeg K lam
    · rw [Set.indicator_apply, if_pos hq, Set.indicator_apply, if_pos (hsub hq),
        Set.indicator_apply, if_pos hq, mul_one]
    · rw [Set.indicator_apply, if_neg hq]
      by_cases h2 : q ∈ {q : R4 | (toMat4 q).det < 0}
      · rw [Set.indicator_apply, if_pos h2, Set.indicator_apply, if_neg hq, mul_zero]
      · rw [Set.indicator_apply, if_neg h2]
  rw [hbase]
  simpa [show ¬(0 : ℝ) < -1 by norm_num] using
    deSitter_fiber_reduction hK (ε := -1) (by norm_num) hlam

private lemma unitEll_frob {sgn T : ℝ} {z : ℝ × ℝ}
    (hsgn : sgn ^ 2 = 1) (hT : T ∈ Ioo (-2 : ℝ) 2) (hy : 0 < z.2) :
    (unitEll sgn T z) 0 0 ^ 2 + (unitEll sgn T z) 0 1 ^ 2 +
      (unitEll sgn T z) 1 0 ^ 2 + (unitEll sgn T z) 1 1 ^ 2 =
      2 + (4 - T ^ 2) / 4 * (hypDistSq z (0, 1) * (4 + hypDistSq z (0, 1))) := by
  have hsq4 : √(4 - T ^ 2) ^ 2 = 4 - T ^ 2 := Real.sq_sqrt (by nlinarith [hT.1, hT.2])
  have hα2 : (sgn * √(4 - T ^ 2) / 2) ^ 2 = (4 - T ^ 2) / 4 := by
    rw [div_pow, mul_pow, hsgn, one_mul, hsq4]; norm_num
  simp only [unitEll, matEll, hypDistSq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
    zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize sgn * √(4 - T ^ 2) / 2 = α at hα2 ⊢
  trans T ^ 2 / 2 + α ^ 2 * (((z.1 ^ 2 + z.2 ^ 2) ^ 2 + 2 * z.1 ^ 2 + 1) / z.2 ^ 2)
  · field_simp [hy.ne']; ring
  · rw [hα2]; field_simp [hy.ne']; ring

private lemma hypDistSq_quad_le_iff {d S : ℝ} (hd : 0 ≤ d) :
    d * (4 + d) ≤ 4 * S ^ 2 ↔ d ≤ 2 * (√(1 + S ^ 2) - 1) := by
  have hsq : √(1 + S ^ 2) ^ 2 = 1 + S ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ √(1 + S ^ 2) := Real.sqrt_nonneg _
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    (have : (d + 2) ^ 2 ≤ (2 * √(1 + S ^ 2)) ^ 2 := by nlinarith
     nlinarith)

private lemma unitDS_frob {ε T : ℝ} (hT : 0 < T ^ 2 - 4 * ε) (q : ℝ × ℝ) :
    (unitDS ε T q) 0 0 ^ 2 + (unitDS ε T q) 0 1 ^ 2 +
      (unitDS ε T q) 1 0 ^ 2 + (unitDS ε T q) 1 1 ^ 2 =
      T ^ 2 - 2 * ε + (T ^ 2 - 4 * ε) * q.2 ^ 2 := by
  have hsqT : √(T ^ 2 - 4 * ε) ^ 2 = T ^ 2 - 4 * ε := Real.sq_sqrt hT.le
  have hsz : √(1 + q.2 ^ 2) ^ 2 = 1 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hcs := Real.sin_sq_add_cos_sq q.1
  simp only [unitDS, matDS, dsCyl, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
    zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination ((1 / 2) + q.2 ^ 2) * hsqT +
    (1 / 2) * √(T ^ 2 - 4 * ε) ^ 2 * (Real.cos q.1 ^ 2 + Real.sin q.1 ^ 2) * hsz +
    (1 / 2) * √(T ^ 2 - 4 * ε) ^ 2 * (1 + q.2 ^ 2) * hcs

/-- Sharp elliptic fiber comparison via Schmidt's 2D hyperbolic isodiametric inequality. -/
private lemma elliptic_fiber_le_disk {K : Set (Fin 2 → ℝ)} (hK : IsSymmBody K)
    {sgn τ T : ℝ} (hsgn : sgn ^ 2 = 1) (hτ : 1 ≤ τ) (hT : T ∈ Ioo (-2 : ℝ) 2) :
    hypArea {z : ℝ × ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet K 1 τ} ≤
      hypArea {z : ℝ × ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet disk 1 τ} := by
  have hτ0 : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
  have h4T : 0 < 4 - T ^ 2 := by nlinarith [hT.1, hT.2]
  have hs4 : 0 < √(4 - T ^ 2) := Real.sqrt_pos.mpr h4T
  have hsq4 : √(4 - T ^ 2) ^ 2 = 4 - T ^ 2 := Real.sq_sqrt h4T.le
  let S : ℝ := (τ - τ⁻¹) / √(4 - T ^ 2)
  have hS : 0 ≤ S := div_nonneg (by linarith [inv_le_one_of_one_le₀ hτ]) hs4.le
  have hrhs : τ ^ 2 + (τ ^ 2)⁻¹ = 2 + (4 - T ^ 2) / 4 * (4 * S ^ 2) := by
    dsimp [S]; rw [div_pow, hsq4]; field_simp [h4T.ne', hτ0.ne']; ring
  have hdisk_eq : {z : ℝ × ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet disk 1 τ} = hypDisk S := by
    ext z; simp only [hypDisk]; refine and_congr_right fun hy => ?_
    have hd0 : 0 ≤ hypDistSq z (0, 1) := by dsimp [hypDistSq]; positivity
    have hc4 : 0 < (4 - T ^ 2) / 4 := by linarith
    rw [condSet_disk_iff (by norm_num) (unitEll_det hsgn hT hy) hτ,
      unitEll_frob hsgn hT hy, hrhs, ← hypDistSq_quad_le_iff hd0]
    exact ⟨fun h => le_of_mul_le_mul_left (by linarith) hc4,
      fun h => by linarith [mul_le_mul_of_nonneg_left h hc4.le]⟩
  rw [hdisk_eq, hypArea_disk hS]
  refine hyperbolic_isodiametric_2d ?_ (fun _ h => h.1) hS ?_
  · obtain ⟨-, -, -, -, -, -, -, hop_cont⟩ := opNorm_props hK
    let f1 : ℝ × ℝ → R4 := fun z =>
      let α := sgn * √(4 - T ^ 2) / 2
      ((T / 2 - α * z.1 / z.2, α * (z.1 ^ 2 + z.2 ^ 2) / z.2),
       (-α / z.2, T / 2 + α * z.1 / z.2))
    let sw : R4 → R4 := fun q => ((q.2.2, -q.1.2), (-q.2.1, q.1.1))
    have hf1 : Measurable f1 := by unfold f1; fun_prop
    have hgm : Measurable fun z : ℝ × ℝ =>
        opNorm K (toMat4 (f1 z)) * opNorm K (toMat4 (sw (f1 z))) :=
      (hop_cont.measurable.comp hf1).mul
        (hop_cont.measurable.comp ((by fun_prop : Measurable sw).comp hf1))
    have heq : {z : ℝ × ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet K 1 τ} =
        {z : ℝ × ℝ | 0 < z.2} ∩
          {z | opNorm K (toMat4 (f1 z)) * opNorm K (toMat4 (sw (f1 z))) ≤ τ ^ 2} := by
      ext z; simp only [mem_inter_iff]; refine and_congr_right fun hy => ?_
      have heA : toMat4 (f1 z) = unitEll sgn T z := by
        ext i j; fin_cases i <;> fin_cases j <;> (simp [toMat4, f1, unitEll, matEll]; try ring)
      have heB : toMat4 (sw (f1 z)) = invSL 1 (unitEll sgn T z) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp [toMat4, sw, f1, invSL, adj2, unitEll, matEll]; try ring)
      simp [condSet, unitEll_det hsgn hT hy, heA, heB]
    rw [heq]
    exact (isOpen_lt continuous_const continuous_snd).measurableSet.inter
      (measurableSet_le hgm measurable_const)
  · intro p ⟨hp, hpK⟩ q ⟨hq, hqK⟩
    have htr := ((condSet_trace_bounds hK (by norm_num) hτ).1 _ hpK _ hqK).1
    have hα2 : (sgn * √(4 - T ^ 2) / 2) ^ 2 = (4 - T ^ 2) / 4 := by
      rw [div_pow, mul_pow, hsgn, one_mul, hsq4]; norm_num
    have htr_eq : (unitEll sgn T p * invSL 1 (unitEll sgn T q)).trace =
        2 + (4 - T ^ 2) / 4 * hypDistSq p q := by
      simp only [unitEll, matEll, invSL, adj2, hypDistSq, Matrix.trace_fin_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul,
        mul_one, mul_zero, zero_add, one_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      generalize sgn * √(4 - T ^ 2) / 2 = α at hα2 ⊢
      trans T ^ 2 / 2 + α ^ 2 * (2 + ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) / (p.2 * q.2))
      · field_simp [hp.ne', hq.ne']; ring
      · rw [hα2]; ring
    have hle := (le_abs_self _).trans htr
    rw [htr_eq, hrhs] at hle
    exact le_of_mul_le_mul_left (by linarith) (show 0 < (4 - T ^ 2) / 4 by linarith)

/-- Sharp de Sitter fiber comparison (`ε = 1` hyperbolic and `ε = -1` reflection) via
`de_sitter_slab_ineq`. -/
private lemma deSitter_fiber_le_disk {K : Set (Fin 2 → ℝ)} (hK : IsSymmBody K)
    {ε τ T : ℝ} (hε : ε ^ 2 = 1) (hτ : 1 ≤ τ) (hT : 0 < T ^ 2 - 4 * ε) :
    volume {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS ε T q ∈ condSet K ε τ} ≤
      volume {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS ε T q ∈ condSet disk ε τ} := by
  have hτ0 : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
  have hsqT : √(T ^ 2 - 4 * ε) ^ 2 = T ^ 2 - 4 * ε := Real.sq_sqrt hT.le
  let a : ℝ := τ + ε * τ⁻¹
  have ha2_eq : τ ^ 2 + (τ ^ 2)⁻¹ - T ^ 2 + 2 * ε = a ^ 2 - T ^ 2 := by
    dsimp [a]; rw [add_sq, mul_pow, hε, one_mul]; field_simp [hτ0.ne']; ring
  by_cases hTa : T ^ 2 ≤ a ^ 2
  · let H : ℝ := √((a ^ 2 - T ^ 2) / (T ^ 2 - 4 * ε))
    have hH : 0 ≤ H := Real.sqrt_nonneg _
    have hH2 : H ^ 2 = (a ^ 2 - T ^ 2) / (T ^ 2 - 4 * ε) :=
      Real.sq_sqrt (div_nonneg (by linarith) hT.le)
    have hdisk_vol :
        volume {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS ε T q ∈ condSet disk ε τ} =
          ENNReal.ofReal (4 * π * H) := by
      have heq : {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS ε T q ∈ condSet disk ε τ} =
          Ioo 0 (2 * π) ×ˢ Icc (-H) H := by
        ext q; simp only [mem_prod, mem_Icc]; refine and_congr_right fun _ => ?_
        rw [condSet_disk_iff hε (unitDS_det hT q) hτ, unitDS_frob hT q,
          ← abs_le, ← sq_le_sq₀ (abs_nonneg _) hH, sq_abs, hH2, le_div_iff₀ hT, ← ha2_eq]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
      rw [heq, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioo, Real.volume_Icc,
        sub_zero,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [hdisk_vol]
    refine de_sitter_slab_ineq ?_ (fun _ (h : _ ∈ Ioo _ _ ∧ _) => ⟨⟨h.1.1.le, h.1.2⟩,
      mem_univ _⟩) hH ?_
    · obtain ⟨-, -, -, -, -, -, -, hop_cont⟩ := opNorm_props hK
      let f1 : ℝ × ℝ → R4 := fun q =>
        let β := √(T ^ 2 - 4 * ε) / 2; let w := dsCyl q
        ((T / 2 + β * w.1, β * (w.2.1 + w.2.2)), (β * (w.2.1 - w.2.2), T / 2 - β * w.1))
      let sw : R4 → R4 := fun p => ((ε * p.2.2, ε * -p.1.2), (ε * -p.2.1, ε * p.1.1))
      have hf1 : Measurable f1 := by unfold f1 dsCyl; fun_prop
      have hgm : Measurable fun q : ℝ × ℝ =>
          opNorm K (toMat4 (f1 q)) * opNorm K (toMat4 (sw (f1 q))) :=
        (hop_cont.measurable.comp hf1).mul
          (hop_cont.measurable.comp ((by fun_prop : Measurable sw).comp hf1))
      have heq : {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS ε T q ∈ condSet K ε τ} =
          (Ioo 0 (2 * π) ×ˢ univ) ∩
            {q | opNorm K (toMat4 (f1 q)) * opNorm K (toMat4 (sw (f1 q))) ≤ τ ^ 2} := by
        ext q
        have heA : toMat4 (f1 q) = unitDS ε T q := by
          ext i j; fin_cases i <;> fin_cases j <;> (simp [toMat4, f1, unitDS, matDS]; try ring)
        have heB : toMat4 (sw (f1 q)) = invSL ε (unitDS ε T q) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            (simp only [Fin.zero_eta, Fin.mk_one];
              dsimp [toMat4, sw, f1, invSL, adj2, unitDS, matDS, Matrix.one_apply]; ring)
        simp [condSet, unitDS_det hT q, heA, heB]
      rw [heq]
      exact (measurableSet_Ioo.prod MeasurableSet.univ).inter
        (measurableSet_le hgm measurable_const)
    · intro p ⟨_, hpK⟩ q ⟨_, hqK⟩
      obtain ⟨htr1, htr2⟩ := (condSet_trace_bounds hK hε hτ).1 _ hpK _ hqK
      have hid1 : (unitDS ε T p * invSL ε (unitDS ε T q)).trace =
          ε * (T ^ 2 / 2 - (T ^ 2 - 4 * ε) / 2 * lorentzIP (dsCyl p) (dsCyl q)) := by
        simp only [unitDS, matDS, invSL, adj2, Matrix.trace_fin_two,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul,
          mul_one, mul_zero, zero_add, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        unfold lorentzIP
        linear_combination -(1 / 2) * ε * ((dsCyl p).1 * (dsCyl q).1 +
          (dsCyl p).2.1 * (dsCyl q).2.1 - (dsCyl p).2.2 * (dsCyl q).2.2) * hsqT
      have hid2 : (unitDS ε T p * unitDS ε T q).trace =
          T ^ 2 / 2 + (T ^ 2 - 4 * ε) / 2 * lorentzIP (dsCyl p) (dsCyl q) := by
        simp only [unitDS, matDS, Matrix.trace_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
          zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        unfold lorentzIP
        linear_combination (1 / 2) * ((dsCyl p).1 * (dsCyl q).1 +
          (dsCyl p).2.1 * (dsCyl q).2.1 - (dsCyl p).2.2 * (dsCyl q).2.2) * hsqT
      have habs_e : |ε| = 1 := abs_eq_one_of_sq hε
      rw [hid1, abs_mul, habs_e, one_mul] at htr1
      rw [hid2] at htr2
      have hhi : (T ^ 2 - 4 * ε) / 2 * lorentzIP (dsCyl p) (dsCyl q) ≤
          τ ^ 2 + (τ ^ 2)⁻¹ - T ^ 2 / 2 := by linarith [(abs_le.mp htr2).2]
      have hlo : (T ^ 2 - 4 * ε) / 2 * (-lorentzIP (dsCyl p) (dsCyl q)) ≤
          τ ^ 2 + (τ ^ 2)⁻¹ - T ^ 2 / 2 := by linarith [(abs_le.mp htr1).2]
      have hrhs_eq : (T ^ 2 - 4 * ε) / 2 * (1 + 2 * H ^ 2) =
          τ ^ 2 + (τ ^ 2)⁻¹ - T ^ 2 / 2 := by
        calc (T ^ 2 - 4 * ε) / 2 * (1 + 2 * H ^ 2)
            = a ^ 2 - T ^ 2 / 2 - 2 * ε := by rw [hH2]; field_simp [hT.ne']; ring
          _ = τ ^ 2 + (τ ^ 2)⁻¹ - T ^ 2 / 2 := by linear_combination -ha2_eq
      have hpos : 0 < (T ^ 2 - 4 * ε) / 2 := half_pos hT
      exact abs_le.mpr
        ⟨by linarith [le_of_mul_le_mul_left (show (T ^ 2 - 4 * ε) / 2 *
            (-lorentzIP (dsCyl p) (dsCyl q)) ≤ (T ^ 2 - 4 * ε) / 2 * (1 + 2 * H ^ 2)
            by linarith) hpos],
         le_of_mul_le_mul_left (by linarith) hpos⟩
  · have hTa' : a ^ 2 < T ^ 2 := not_le.mp hTa
    have hempty : {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS ε T q ∈ condSet K ε τ} = ∅ := by
      ext q; simp only [mem_empty_iff_false, iff_false]
      rintro ⟨-, hqK⟩
      have htr_q : (unitDS ε T q).trace = T := by
        simp [unitDS, matDS, Matrix.trace_fin_two]
      have ha_nn : 0 ≤ a := by
        have hinv : τ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hτ
        have heq_a : a = τ + ε * τ⁻¹ := rfl
        rcases sq_eq_one_iff.mp hε with h1 | h1 <;>
          (rw [heq_a, h1]; linarith [inv_nonneg.mpr (zero_le_one.trans hτ)])
      have hle : |T| ≤ a := by
        rcases sq_eq_one_iff.mp hε with rfl | rfl
        · simpa [htr_q, a] using (condSet_trace_bounds hK hε hτ).2.1 rfl _ hqK
        · simpa [htr_q, a, sub_eq_add_neg] using (condSet_trace_bounds hK hε hτ).2.2 rfl _ hqK
      nlinarith [sq_abs T, abs_nonneg T]
    rw [hempty, measure_empty]; exact bot_le

private lemma isSymmBody_symm {K : Set (Fin 2 → ℝ)}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (h0 : (0 : Fin 2 → ℝ) ∈ interior K) :
    IsSymmBody (K ∩ -K) :=
  ⟨hconv.inter hconv.neg, hcomp.inter hcomp.neg,
   by rw [interior_inter]; refine ⟨h0, ?_⟩
      obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
      exact mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun x hx =>
        show -x ∈ K from hb (by simpa [mem_ball, dist_zero_right] using hx)⟩),
   fun _ ⟨h1, h2⟩ => ⟨h2, by simpa using h1⟩⟩

/-- Sharp orientation-preserving inequality `ρ⁺(K, λ) ≤ ρ⁺(disk, λ)` for every compact convex body
`K ⊆ ℝ²` with `0 ∈ interior K` and every `λ ≥ 1`. -/
theorem rhoPos_le (K : Set (Fin 2 → ℝ)) (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (h0 : (0 : Fin 2 → ℝ) ∈ interior K) (lam : ℝ) (hlam : 1 ≤ lam) :
    rhoPos K lam ≤ rhoPos disk lam := by
  have hKs := isSymmBody_symm hconv hcomp h0
  have hsub : RsetPos K lam ⊆ RsetPos (K ∩ -K) lam := fun _ ⟨hA, hd⟩ =>
    ⟨rset_subset_symm h0 (lt_of_lt_of_le zero_lt_one hlam) hA, hd⟩
  refine (show rhoPos K lam ≤ rhoPos (K ∩ -K) lam from lintegral_mono_set hsub).trans ?_
  rw [rhoPos_disintegration hKs hlam, rhoPos_disintegration isSymmBody_disk hlam]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun τ hτ =>
      mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun T hT =>
        mul_le_mul_right (elliptic_fiber_le_disk hKs (by norm_num) hτ.1.le hT) _) _) 4
  · exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun τ hτ =>
      mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun T hT =>
        mul_le_mul_right (elliptic_fiber_le_disk hKs (by norm_num) hτ.1.le hT) _) _) 4
  · exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun τ hτ =>
      mul_le_mul_right (setLIntegral_mono'
        (isOpen_lt continuous_const (by fun_prop)).measurableSet fun T hT =>
          mul_le_mul_right (deSitter_fiber_le_disk hKs (by norm_num) hτ.1.le hT) _) _) 4

/-- Sharp orientation-reversing inequality `ρ⁻(K, λ) ≤ ρ⁻(disk, λ)` for every compact convex body
`K ⊆ ℝ²` with `0 ∈ interior K` and every `λ ≥ 1`. -/
theorem rhoNeg_le (K : Set (Fin 2 → ℝ)) (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (h0 : (0 : Fin 2 → ℝ) ∈ interior K) (lam : ℝ) (hlam : 1 ≤ lam) :
    rhoNeg K lam ≤ rhoNeg disk lam := by
  have hKs := isSymmBody_symm hconv hcomp h0
  have hsub : RsetNeg K lam ⊆ RsetNeg (K ∩ -K) lam := fun _ ⟨hA, hd⟩ =>
    ⟨rset_subset_symm h0 (lt_of_lt_of_le zero_lt_one hlam) hA, hd⟩
  refine (show rhoNeg K lam ≤ rhoNeg (K ∩ -K) lam from lintegral_mono_set hsub).trans ?_
  rw [rhoNeg_disintegration hKs hlam, rhoNeg_disintegration isSymmBody_disk hlam]
  exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun τ hτ =>
    mul_le_mul_right (setLIntegral_mono'
      (isOpen_lt continuous_const (by fun_prop)).measurableSet fun T hT =>
        mul_le_mul_right (deSitter_fiber_le_disk hKs (by norm_num) hτ.1.le hT) _) _) 4

/-- Semicircle integral `∫_{-a}^a √(a² - T²) dT = π a² / 2` for `a ≥ 0`. -/
private lemma semicircle_lintegral {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ T in Ioo (-a) a, ENNReal.ofReal √(a ^ 2 - T ^ 2)) = ENNReal.ofReal (π * a ^ 2 / 2) ∧
    (∫ T in (-a)..a, √(a ^ 2 - T ^ 2)) = π * a ^ 2 / 2 := by
  have hint_val : (∫ T in (-a)..a, √(a ^ 2 - T ^ 2)) = π * a ^ 2 / 2 := by
    rcases eq_or_lt_of_le ha with rfl | hap
    · simp
    · have hsub := intervalIntegral.integral_deriv_smul_comp (E := ℝ)
        (f := fun θ : ℝ => a * Real.sin θ) (f' := fun θ : ℝ => a * Real.cos θ)
        (g := fun T : ℝ => √(a ^ 2 - T ^ 2)) (a := -(π / 2)) (b := π / 2)
        (fun θ _ => (Real.hasDerivAt_sin θ).const_mul a)
        (by fun_prop) (by fun_prop)
      simp only [Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one, smul_eq_mul,
        Function.comp_def] at hsub
      rw [← hsub]
      have hcongr : ∫ θ in -(π / 2)..(π / 2), a * Real.cos θ * √(a ^ 2 - (a * Real.sin θ) ^ 2) =
          ∫ θ in -(π / 2)..(π / 2), a ^ 2 * Real.cos θ ^ 2 := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
        rw [show a ^ 2 - (a * Real.sin θ) ^ 2 = (a * Real.cos θ) ^ 2 by
          linear_combination -a ^ 2 * Real.sin_sq_add_cos_sq θ,
          Real.sqrt_sq (mul_nonneg hap.le hc)]; ring
      rw [hcongr, intervalIntegral.integral_const_mul]
      let G : ℝ → ℝ := fun θ => θ / 2 + Real.sin (2 * θ) / 4
      have hGd : ∀ θ ∈ uIcc (-(π / 2)) (π / 2), HasDerivAt G (Real.cos θ ^ 2) θ := fun θ _ => by
        have hc := HasDerivAt.comp θ (Real.hasDerivAt_sin (2 * θ))
          (((hasDerivAt_id θ).const_mul 2).congr_deriv (mul_one 2))
        have h1 : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ := by
          simpa only [Function.comp_def, id_eq] using hc
        refine (((hasDerivAt_id θ).div_const 2).add (h1.div_const 4)).congr_deriv ?_
        rw [Real.cos_two_mul]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
        ((by fun_prop : Continuous fun θ => Real.cos θ ^ 2).intervalIntegrable _ _)]
      dsimp [G]
      rw [show 2 * (π / 2) = π by ring, show 2 * -(π / 2) = -π by ring,
        Real.sin_pi, Real.sin_neg, Real.sin_pi]; ring
  have hle : -a ≤ a := by linarith
  have hiv : IntervalIntegrable (fun T : ℝ => √(a ^ 2 - T ^ 2)) volume (-a) a :=
    ((by fun_prop : Continuous fun T => √(a ^ 2 - T ^ 2)).intervalIntegrable _ _)
  refine ⟨?_, hint_val⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hiv)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => Real.sqrt_nonneg _),
    ← intervalIntegral.integral_of_le hle, hint_val]

/-- Radial integral `4 ∫₁^λ τ⁻¹ π² (τ - τ⁻¹)² dτ = 2 π² (λ² - λ⁻² - 4 log λ)` for `λ ≥ 1`. -/
private lemma tau_disk_lintegral {lam : ℝ} (hlam : 1 ≤ lam) :
    4 * (∫⁻ τ in Ioo 1 lam, ENNReal.ofReal (τ⁻¹ * (π ^ 2 * (τ - τ⁻¹) ^ 2))) =
      ENNReal.ofReal (2 * π ^ 2 * (lam ^ 2 - (lam ^ 2)⁻¹ - 4 * Real.log lam)) ∧
    0 ≤ lam ^ 2 - (lam ^ 2)⁻¹ - 4 * Real.log lam := by
  let f : ℝ → ℝ := fun τ => τ⁻¹ * (τ - τ⁻¹) ^ 2
  let F : ℝ → ℝ := fun τ => (τ ^ 2 - (τ ^ 2)⁻¹ - 4 * Real.log τ) / 2
  have hFd : ∀ τ ∈ uIcc 1 lam, HasDerivAt F (f τ) τ := fun τ hτ => by
    rw [uIcc_of_le hlam] at hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le zero_lt_one hτ.1
    refine ((((hasDerivAt_pow 2 τ).sub ((hasDerivAt_pow 2 τ).inv (sq_pos_of_pos hτ0).ne')).sub
      ((Real.hasDerivAt_log hτ0.ne').const_mul 4)).div_const 2).congr_deriv ?_
    dsimp [f]; field_simp [hτ0.ne']; ring
  have hinv_c : ContinuousOn (fun τ : ℝ => τ⁻¹) (Icc 1 lam) :=
    continuousOn_inv₀.mono fun _ h => (lt_of_lt_of_le zero_lt_one h.1).ne'
  have hiv : IntervalIntegrable f volume 1 lam :=
    (hinv_c.mul ((continuousOn_id.sub hinv_c).pow 2)).intervalIntegrable_of_Icc hlam
  have hftc : ∫ τ in (1 : ℝ)..lam, f τ = F lam := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hiv]
    have hF1 : F 1 = 0 := by simp [F]
    rw [hF1, sub_zero]
  have hf_nn : 0 ≤ F lam := by
    rw [← hftc]
    exact intervalIntegral.integral_nonneg hlam fun τ hτ =>
      mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hτ.1)) (sq_nonneg _)
  refine ⟨?_, by dsimp [F] at hf_nn; linarith⟩
  have hiv' : IntervalIntegrable (fun τ : ℝ => π ^ 2 * f τ) volume 1 lam := hiv.const_mul (π ^ 2)
  have heq : (∫⁻ τ in Ioo 1 lam, ENNReal.ofReal (τ⁻¹ * (π ^ 2 * (τ - τ⁻¹) ^ 2))) =
      ∫⁻ τ in Ioc 1 lam, ENNReal.ofReal (π ^ 2 * f τ) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setLIntegral_congr_fun measurableSet_Ioc fun τ _ => by
      congr 1; dsimp [f]; ring
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlam).mp hiv')
      (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ =>
        mul_nonneg (sq_nonneg π)
          (mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans hτ.1).le) (sq_nonneg _))),
    ← intervalIntegral.integral_of_le hlam, intervalIntegral.integral_const_mul, hftc,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; dsimp [F]; ring

/-- Exact `GL⁺(2, ℝ)` Haar measure of the unit disk:
`ρ⁺(disk, λ) = 2 π² (λ² - λ⁻² - 4 log λ)` for `λ ≥ 1`. -/
theorem rhoPos_disk (lam : ℝ) (hlam : 1 ≤ lam) :
    rhoPos disk lam =
      ENNReal.ofReal (2 * π ^ 2 * (lam ^ 2 - (lam ^ 2)⁻¹ - 4 * Real.log lam)) := by
  rw [rhoPos_disintegration isSymmBody_disk hlam]
  have hcont_sq : ∀ c : ℝ, Continuous fun T : ℝ => √(c ^ 2 - T ^ 2) := fun _ => by fun_prop
  have hell_val : ∀ (sgn : ℝ), sgn ^ 2 = 1 → ∀ τ ∈ Ioo (1 : ℝ) lam,
      (∫⁻ T in Ioo (-2 : ℝ) 2, ENNReal.ofReal (√(4 - T ^ 2) / 2) *
        hypArea {z : ℝ × ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet disk 1 τ}) =
      ENNReal.ofReal (π * ((∫ T in (-2 : ℝ)..2, √((τ + τ⁻¹) ^ 2 - T ^ 2)) - 2 * π)) := by
    intro sgn hsgn τ hτ
    have hτ1 : 1 ≤ τ := hτ.1.le
    have hτ0 : 0 < τ := zero_lt_one.trans hτ.1
    let a : ℝ := τ + τ⁻¹
    have ha2 : 2 ≤ a := by
      dsimp [a]; have := mul_inv_cancel₀ hτ0.ne'; nlinarith [sq_nonneg (τ - 1)]
    have hcongr : (∫⁻ T in Ioo (-2 : ℝ) 2, ENNReal.ofReal (√(4 - T ^ 2) / 2) *
        hypArea {z : ℝ × ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet disk 1 τ}) =
        ∫⁻ T in Ioo (-2 : ℝ) 2, ENNReal.ofReal (π * (√(a ^ 2 - T ^ 2) - √(4 - T ^ 2))) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun T hT => ?_
      have h4T : 0 < 4 - T ^ 2 := by nlinarith [hT.1, hT.2]
      have hs4 : 0 < √(4 - T ^ 2) := Real.sqrt_pos.mpr h4T
      have hsq4 : √(4 - T ^ 2) ^ 2 = 4 - T ^ 2 := Real.sq_sqrt h4T.le
      let S : ℝ := (τ - τ⁻¹) / √(4 - T ^ 2)
      have hS : 0 ≤ S := div_nonneg (by linarith [inv_le_one_of_one_le₀ hτ1]) hs4.le
      have hrhs : τ ^ 2 + (τ ^ 2)⁻¹ = 2 + (4 - T ^ 2) / 4 * (4 * S ^ 2) := by
        dsimp [S]; rw [div_pow, hsq4]; field_simp [h4T.ne', hτ0.ne']; ring
      have hset : {z : ℝ × ℝ | 0 < z.2 ∧ unitEll sgn T z ∈ condSet disk 1 τ} = hypDisk S := by
        ext z; simp only [hypDisk]; refine and_congr_right fun hy => ?_
        have hd0 : 0 ≤ hypDistSq z (0, 1) := by dsimp [hypDistSq]; positivity
        have hc4 : 0 < (4 - T ^ 2) / 4 := by linarith
        rw [condSet_disk_iff (by norm_num) (unitEll_det hsgn hT hy) hτ1,
          unitEll_frob hsgn hT hy, hrhs, ← hypDistSq_quad_le_iff hd0]
        exact ⟨fun h => le_of_mul_le_mul_left (by linarith) hc4,
          fun h => by linarith [mul_le_mul_of_nonneg_left h hc4.le]⟩
      rw [hset, hypArea_disk hS, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1S : √(1 + S ^ 2) = √(a ^ 2 - T ^ 2) / √(4 - T ^ 2) := by
        rw [← Real.sqrt_div (by nlinarith [hT.1, hT.2, ha2])]; congr 1
        dsimp [S, a]; rw [div_pow, hsq4]; field_simp [h4T.ne', hτ0.ne']; ring
      rw [h1S]; field_simp [hs4.ne']
    rw [hcongr, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hiv1 : IntervalIntegrable (fun T : ℝ => √(a ^ 2 - T ^ 2)) volume (-2) 2 :=
      (hcont_sq a).intervalIntegrable (-2) 2
    have hiv2 : IntervalIntegrable (fun T : ℝ => √(4 - T ^ 2)) volume (-2) 2 :=
      ((by fun_prop : Continuous fun T : ℝ => √(4 - T ^ 2)).intervalIntegrable (-2) 2)
    have hiv := (hiv1.sub hiv2).const_mul π
    have hle2 : (-2 : ℝ) ≤ 2 := by norm_num
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle2).mp hiv)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun T _ =>
          mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith)))),
      ← intervalIntegral.integral_of_le hle2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hiv1 hiv2]
    have hsemi2 : ∫ T in (-2 : ℝ)..2, √(4 - T ^ 2) = 2 * π := by
      have h := (semicircle_lintegral (a := 2) (by norm_num)).2
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at h; linarith
    rw [hsemi2]
  have hhyp_val : ∀ τ ∈ Ioo (1 : ℝ) lam,
      (∫⁻ T in {T : ℝ | 0 < T ^ 2 - 4 * (1 : ℝ)}, ENNReal.ofReal (√(T ^ 2 - 4 * 1) / 2) *
        volume {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS 1 T q ∈ condSet disk 1 τ}) =
      ENNReal.ofReal (2 * π * ((π * (τ + τ⁻¹) ^ 2 / 2) -
        ∫ T in (-2 : ℝ)..2, √((τ + τ⁻¹) ^ 2 - T ^ 2))) := by
    intro τ hτ
    have hτ1 : 1 ≤ τ := hτ.1.le
    have hτ0 : 0 < τ := zero_lt_one.trans hτ.1
    let a : ℝ := τ + τ⁻¹
    have ha2 : 2 < a := by
      dsimp [a]; have := mul_inv_cancel₀ hτ0.ne'
      nlinarith [sq_pos_of_pos (show 0 < τ - 1 by linarith [hτ.1])]
    have hcongr : (∫⁻ T in {T : ℝ | 0 < T ^ 2 - 4 * (1 : ℝ)},
        ENNReal.ofReal (√(T ^ 2 - 4 * 1) / 2) *
          volume {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS 1 T q ∈ condSet disk 1 τ}) =
        ∫⁻ T in Ioo (-a) (-2) ∪ Ioo 2 a, ENNReal.ofReal (2 * π * √(a ^ 2 - T ^ 2)) := by
      have hm1 : MeasurableSet {T : ℝ | 0 < T ^ 2 - 4 * (1 : ℝ)} :=
        (isOpen_lt continuous_const (by fun_prop)).measurableSet
      have hm2 : MeasurableSet (Ioo (-a) (-2) ∪ Ioo 2 a) :=
        measurableSet_Ioo.union measurableSet_Ioo
      rw [← lintegral_indicator hm1, ← lintegral_indicator hm2]
      refine lintegral_congr fun T => ?_
      by_cases hT : 0 < T ^ 2 - 4 * (1 : ℝ)
      · have ha_id : τ ^ 2 + (τ ^ 2)⁻¹ - T ^ 2 + 2 * (1 : ℝ) = a ^ 2 - T ^ 2 := by
          dsimp [a]; field_simp [hτ0.ne']; ring
        by_cases hmem : T ∈ Ioo (-a) (-2) ∪ Ioo 2 a
        · have hTa : T ^ 2 < a ^ 2 := by rcases hmem with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
          let H : ℝ := √((a ^ 2 - T ^ 2) / (T ^ 2 - 4))
          have hH : 0 ≤ H := Real.sqrt_nonneg _
          have hH2 : H ^ 2 = (a ^ 2 - T ^ 2) / (T ^ 2 - 4) :=
            Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
          have hset : {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS 1 T q ∈ condSet disk 1 τ} =
              Ioo 0 (2 * π) ×ˢ Icc (-H) H := by
            ext q; simp only [mem_prod, mem_Icc]; refine and_congr_right fun _ => ?_
            rw [condSet_disk_iff (by norm_num) (unitDS_det hT q) hτ1, unitDS_frob hT q,
              ← abs_le, ← sq_le_sq₀ (abs_nonneg _) hH, sq_abs, hH2, le_div_iff₀ (by linarith)]
            exact ⟨fun h => by linarith, fun h => by linarith⟩
          simp only [Set.indicator_apply, show T ∈ {T : ℝ | 0 < T ^ 2 - 4 * (1 : ℝ)} from hT,
            ↓reduceIte, hmem, hset, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioo,
            Real.volume_Icc, sub_zero]
          have h2H : H - -H = 2 * H := by ring
          rw [h2H, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hsT : 0 < √(T ^ 2 - 4) := Real.sqrt_pos.mpr (by linarith)
          rw [mul_one, show H = √(a ^ 2 - T ^ 2) / √(T ^ 2 - 4) from
            Real.sqrt_div (by linarith) _]
          field_simp [hsT.ne']
        · have hTa : a ^ 2 ≤ T ^ 2 := by
            by_contra h; have hlt := not_le.mp h
            have habs : |T| < a := by nlinarith [sq_abs T, abs_nonneg T]
            have habs2 : 2 < |T| := by nlinarith [sq_abs T, abs_nonneg T]
            rcases abs_lt.mp habs with ⟨h1, h2⟩
            have hTne0 : T ≠ 0 := fun h => by rw [h, abs_zero] at habs2; linarith
            rcases lt_or_gt_of_ne hTne0 with hn | hp
            · rw [abs_of_neg hn] at habs2; exact hmem (Or.inl ⟨h1, by linarith⟩)
            · rw [abs_of_pos hp] at habs2; exact hmem (Or.inr ⟨habs2, h2⟩)
          simp only [Set.indicator_apply, show T ∈ {T : ℝ | 0 < T ^ 2 - 4 * (1 : ℝ)} from hT,
            ↓reduceIte, if_neg hmem]
          rcases eq_or_lt_of_le hTa with heq_a | hgt_a
          · have hset : {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS 1 T q ∈ condSet disk 1 τ} =
                Ioo 0 (2 * π) ×ˢ ({0} : Set ℝ) := by
              ext q; simp only [mem_prod, mem_singleton_iff]
              refine and_congr_right fun _ => ?_
              rw [condSet_disk_iff (by norm_num) (unitDS_det hT q) hτ1, unitDS_frob hT q]
              have hT4 : 0 < T ^ 2 - 4 := by linarith
              refine ⟨fun h => ?_, fun h => by rw [h]; linarith [ha_id, heq_a]⟩
              have hq0 : (T ^ 2 - 4) * q.2 ^ 2 ≤ 0 := by linarith [ha_id, heq_a]
              exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hq0 hT4) (sq_nonneg
                _))
            rw [hset, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]; simp
          · have hset : {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS 1 T q ∈ condSet disk 1 τ} =
                ∅ := by
              ext q; simp only [mem_empty_iff_false, iff_false]
              rintro ⟨-, hq⟩
              rw [condSet_disk_iff (by norm_num) (unitDS_det hT q) hτ1, unitDS_frob hT q] at hq
              linarith [show 0 ≤ (T ^ 2 - 4 * 1) * q.2 ^ 2 from mul_nonneg hT.le (sq_nonneg _)]
            rw [hset, measure_empty, mul_zero]
      · have hnm : T ∉ Ioo (-a) (-2) ∪ Ioo 2 a := by
          rintro (⟨_, _⟩ | ⟨_, _⟩) <;> apply hT <;> nlinarith
        rw [Set.indicator_apply, if_neg (show T ∉ {T : ℝ | 0 < T ^ 2 - 4 * 1} from hT),
          Set.indicator_apply, if_neg hnm]
    rw [hcongr]
    have hdisj : Disjoint (Ioo (-a) (-2)) (Ioo 2 a) :=
      Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1]
    have hsplit : ∀ u v : ℝ, u ≤ v →
        ∫⁻ T in Ioo u v, ENNReal.ofReal (2 * π * √(a ^ 2 - T ^ 2)) =
          ENNReal.ofReal (2 * π * ∫ T in u..v, √(a ^ 2 - T ^ 2)) := fun u v huv => by
      have hiv : IntervalIntegrable (fun T : ℝ => 2 * π * √(a ^ 2 - T ^ 2)) volume u v :=
        ((hcont_sq a).intervalIntegrable u v).const_mul (2 * π)
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp hiv)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ =>
            mul_nonneg (by positivity) (Real.sqrt_nonneg _)),
        ← intervalIntegral.integral_of_le huv, intervalIntegral.integral_const_mul]
    have hi_nn : ∀ u v : ℝ, u ≤ v → 0 ≤ 2 * π * ∫ T in u..v, √(a ^ 2 - T ^ 2) :=
      fun u v huv => mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg huv fun _ _ => Real.sqrt_nonneg _)
    rw [lintegral_union measurableSet_Ioo hdisj,
      hsplit (-a) (-2) (by linarith), hsplit 2 a (by linarith),
      ← ENNReal.ofReal_add (hi_nn (-a) (-2) (by linarith)) (hi_nn 2 a (by linarith))]
    congr 1
    have htot := (semicircle_lintegral (a := a) (by linarith)).2
    have hi_sq : ∀ c d : ℝ, IntervalIntegrable (fun T : ℝ => √(a ^ 2 - T ^ 2)) volume c d :=
      fun c d => (hcont_sq a).intervalIntegrable c d
    have hc1 := intervalIntegral.integral_add_adjacent_intervals (hi_sq (-a) (-2)) (hi_sq (-2) 2)
    have hc2 := intervalIntegral.integral_add_adjacent_intervals (hi_sq (-a) 2) (hi_sq 2 a)
    dsimp only [a] at htot hc1 hc2 ⊢; rw [← mul_add]; exact congr_arg (2 * π * ·) (by linarith)
  rw [← mul_add, ← mul_add]
  have hsum : ((∫⁻ τ in Ioo 1 lam, ENNReal.ofReal τ⁻¹ *
        ∫⁻ T in Ioo (-2 : ℝ) 2, ENNReal.ofReal (√(4 - T ^ 2) / 2) *
          hypArea {z : ℝ × ℝ | 0 < z.2 ∧ unitEll 1 T z ∈ condSet disk 1 τ}) +
      (∫⁻ τ in Ioo 1 lam, ENNReal.ofReal τ⁻¹ *
        ∫⁻ T in Ioo (-2 : ℝ) 2, ENNReal.ofReal (√(4 - T ^ 2) / 2) *
          hypArea {z : ℝ × ℝ | 0 < z.2 ∧ unitEll (-1) T z ∈ condSet disk 1 τ}) +
      (∫⁻ τ in Ioo 1 lam, ENNReal.ofReal τ⁻¹ *
        ∫⁻ T in {T : ℝ | 0 < T ^ 2 - 4 * (1 : ℝ)}, ENNReal.ofReal (√(T ^ 2 - 4 * 1) / 2) *
          volume {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS 1 T q ∈ condSet disk 1 τ})) =
      ∫⁻ τ in Ioo 1 lam, ENNReal.ofReal (τ⁻¹ * (π ^ 2 * (τ - τ⁻¹) ^ 2)) := by
    let efn : ℝ → ℝ := fun τ => π * ((∫ T in (-2 : ℝ)..2, √((τ + τ⁻¹) ^ 2 - T ^ 2)) - 2 * π)
    let hfn : ℝ → ℝ := fun τ =>
      2 * π * (π * (τ + τ⁻¹) ^ 2 / 2 - ∫ T in (-2 : ℝ)..2, √((τ + τ⁻¹) ^ 2 - T ^ 2))
    have he1 := setLIntegral_congr_fun (μ := volume) measurableSet_Ioo fun τ hτ =>
      show ENNReal.ofReal τ⁻¹ * (∫⁻ T in Ioo (-2 : ℝ) 2, ENNReal.ofReal (√(4 - T ^ 2) / 2) *
          hypArea {z : ℝ × ℝ | 0 < z.2 ∧ unitEll 1 T z ∈ condSet disk 1 τ}) =
        ENNReal.ofReal (τ⁻¹ * efn τ) by
        rw [hell_val 1 (by norm_num) τ hτ,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (zero_lt_one.trans hτ.1).le)]
    have he2 := setLIntegral_congr_fun (μ := volume) measurableSet_Ioo fun τ hτ =>
      show ENNReal.ofReal τ⁻¹ * (∫⁻ T in Ioo (-2 : ℝ) 2, ENNReal.ofReal (√(4 - T ^ 2) / 2) *
          hypArea {z : ℝ × ℝ | 0 < z.2 ∧ unitEll (-1) T z ∈ condSet disk 1 τ}) =
        ENNReal.ofReal (τ⁻¹ * efn τ) by
        rw [hell_val (-1) (by norm_num) τ hτ,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (zero_lt_one.trans hτ.1).le)]
    have hh := setLIntegral_congr_fun (μ := volume) measurableSet_Ioo fun τ hτ =>
      show ENNReal.ofReal τ⁻¹ * (∫⁻ T in {T : ℝ | 0 < T ^ 2 - 4 * (1 : ℝ)},
          ENNReal.ofReal (√(T ^ 2 - 4 * 1) / 2) *
            volume {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS 1 T q ∈ condSet disk 1 τ}) =
        ENNReal.ofReal (τ⁻¹ * hfn τ) by
        rw [hhyp_val τ hτ, ← ENNReal.ofReal_mul (inv_nonneg.mpr (zero_lt_one.trans hτ.1).le)]
    have hint_meas : Measurable fun τ : ℝ => ∫ T in (-2 : ℝ)..2, √((τ + τ⁻¹) ^ 2 - T ^ 2) := by
      have hgm : StronglyMeasurable
          (Function.uncurry fun τ T : ℝ => √((τ + τ⁻¹) ^ 2 - T ^ 2)) :=
        (by unfold Function.uncurry; fun_prop : Measurable _).stronglyMeasurable
      have hpm := (hgm.integral_prod_right' (ν := volume.restrict (Ioc (-2 : ℝ) 2))).measurable
      convert hpm using 1; ext τ; exact intervalIntegral.integral_of_le (by norm_num)
    have hme : Measurable fun τ : ℝ => ENNReal.ofReal (τ⁻¹ * efn τ) :=
      ENNReal.measurable_ofReal.comp (measurable_inv.mul
        (measurable_const.mul (hint_meas.sub measurable_const)))
    rw [he1, he2, hh, add_assoc, ← lintegral_add_left hme, ← lintegral_add_left hme]
    refine setLIntegral_congr_fun (μ := volume) measurableSet_Ioo fun τ hτ => ?_
    have hτ0 : 0 < τ := zero_lt_one.trans hτ.1
    have ha2 : 2 ≤ τ + τ⁻¹ := by
      have := mul_inv_cancel₀ hτ0.ne'; nlinarith [sq_nonneg (τ - 1)]
    have he_nn : 0 ≤ τ⁻¹ * efn τ := by
      refine mul_nonneg (inv_nonneg.mpr hτ0.le) (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ?_))
      have hsemi2 : 2 * π = ∫ T in (-2 : ℝ)..2, √(4 - T ^ 2) := by
        have h := (semicircle_lintegral (a := 2) (by norm_num)).2
        rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at h; linarith
      rw [hsemi2]
      exact intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
        ((by fun_prop : Continuous fun T : ℝ => √(4 - T ^ 2)).intervalIntegrable (-2) 2)
        ((hcont_sq (τ + τ⁻¹)).intervalIntegrable (-2) 2)
        fun T _ => Real.sqrt_le_sqrt (by nlinarith)
    have hh_nn : 0 ≤ τ⁻¹ * hfn τ := by
      refine mul_nonneg (inv_nonneg.mpr hτ0.le) (mul_nonneg (by positivity) (sub_nonneg.mpr ?_))
      rw [← (semicircle_lintegral (a := τ + τ⁻¹) (by linarith)).2]
      have hc1 := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_sq (τ + τ⁻¹)).intervalIntegrable (μ := volume) (-(τ + τ⁻¹)) (-2))
        ((hcont_sq (τ + τ⁻¹)).intervalIntegrable (-2) 2)
      have hc2 := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_sq (τ + τ⁻¹)).intervalIntegrable (μ := volume) (-(τ + τ⁻¹)) 2)
        ((hcont_sq (τ + τ⁻¹)).intervalIntegrable 2 (τ + τ⁻¹))
      have p1 : 0 ≤ ∫ T in (-(τ + τ⁻¹))..(-2), √((τ + τ⁻¹) ^ 2 - T ^ 2) :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => Real.sqrt_nonneg _
      have p2 : 0 ≤ ∫ T in (2 : ℝ)..(τ + τ⁻¹), √((τ + τ⁻¹) ^ 2 - T ^ 2) :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => Real.sqrt_nonneg _
      linarith
    rw [← ENNReal.ofReal_add he_nn hh_nn, ← ENNReal.ofReal_add he_nn (add_nonneg he_nn hh_nn)]
    congr 1; dsimp [efn, hfn]
    have hsq_id : (τ + τ⁻¹) ^ 2 - 4 = (τ - τ⁻¹) ^ 2 := by field_simp [hτ0.ne']; ring
    linear_combination τ⁻¹ * π ^ 2 * hsq_id
  clear hcont_sq hell_val hhyp_val; rw [hsum, (tau_disk_lintegral hlam).1]

/-- Exact `GL⁻(2, ℝ)` Haar measure of the unit disk:
`ρ⁻(disk, λ) = 2 π² (λ² - λ⁻² - 4 log λ)` for `λ ≥ 1`. -/
theorem rhoNeg_disk (lam : ℝ) (hlam : 1 ≤ lam) :
    rhoNeg disk lam =
      ENNReal.ofReal (2 * π ^ 2 * (lam ^ 2 - (lam ^ 2)⁻¹ - 4 * Real.log lam)) := by
  rw [rhoNeg_disintegration isSymmBody_disk hlam]
  have href_val : ∀ τ ∈ Ioo (1 : ℝ) lam,
      (∫⁻ T in {T : ℝ | 0 < T ^ 2 - 4 * (-1 : ℝ)},
        ENNReal.ofReal (√(T ^ 2 - 4 * (-1)) / 2) *
          volume {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS (-1) T q ∈ condSet disk (-1) τ}) =
      ENNReal.ofReal (π ^ 2 * (τ - τ⁻¹) ^ 2) := by
    intro τ hτ
    have hτ1 : 1 ≤ τ := hτ.1.le
    have hτ0 : 0 < τ := zero_lt_one.trans hτ.1
    let b : ℝ := τ - τ⁻¹
    have hb : 0 < b := by dsimp [b]; linarith [inv_lt_one_of_one_lt₀ hτ.1]
    have hU : {T : ℝ | 0 < T ^ 2 - 4 * (-1 : ℝ)} = univ := by
      ext T;
      exact ⟨fun _ => mem_univ _, fun _ => show 0 < T ^ 2 - 4 * (-1 : ℝ) by nlinarith [sq_nonneg T]⟩
    have hcongr : (∫⁻ T in (univ : Set ℝ), ENNReal.ofReal (√(T ^ 2 - 4 * (-1)) / 2) *
        volume {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS (-1) T q ∈ condSet disk (-1) τ}) =
        ∫⁻ T in Ioo (-b) b, ENNReal.ofReal (2 * π * √(b ^ 2 - T ^ 2)) := by
      rw [setLIntegral_univ, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun T => ?_
      have hT : 0 < T ^ 2 - 4 * (-1 : ℝ) := by nlinarith [sq_nonneg T]
      have hb_id : τ ^ 2 + (τ ^ 2)⁻¹ - T ^ 2 - 2 = b ^ 2 - T ^ 2 := by
        dsimp [b]; field_simp [hτ0.ne']; ring
      by_cases hmem : T ∈ Ioo (-b) b
      · have hTb : T ^ 2 < b ^ 2 := by nlinarith [hmem.1, hmem.2]
        let H : ℝ := √((b ^ 2 - T ^ 2) / (T ^ 2 + 4))
        have hH : 0 ≤ H := Real.sqrt_nonneg _
        have hH2 : H ^ 2 = (b ^ 2 - T ^ 2) / (T ^ 2 + 4) :=
          Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
        have hset : {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS (-1) T q ∈ condSet disk (-1) τ} =
            Ioo 0 (2 * π) ×ˢ Icc (-H) H := by
          ext q; simp only [mem_prod, mem_Icc]; refine and_congr_right fun _ => ?_
          rw [condSet_disk_iff (by norm_num) (unitDS_det hT q) hτ1, unitDS_frob hT q,
            ← abs_le, ← sq_le_sq₀ (abs_nonneg _) hH, sq_abs, hH2, le_div_iff₀ (by positivity)]
          exact ⟨fun h => by linarith, fun h => by linarith⟩
        simp only [Set.indicator_apply, if_pos hmem, hset, Measure.volume_eq_prod ℝ ℝ,
          Measure.prod_prod, Real.volume_Ioo, Real.volume_Icc, sub_zero]
        have h2H : H - -H = 2 * H := by ring
        rw [h2H, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hsT : 0 < √(T ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
        rw [show T ^ 2 - 4 * (-1 : ℝ) = T ^ 2 + 4 by ring,
          show H = √(b ^ 2 - T ^ 2) / √(T ^ 2 + 4) from Real.sqrt_div (by linarith) _]
        field_simp [hsT.ne']
      · have hTb : b ^ 2 ≤ T ^ 2 := by
          by_contra h; exact hmem (abs_lt.mp (by nlinarith [not_le.mp h, sq_abs T, abs_nonneg T]))
        simp only [Set.indicator_apply, if_neg hmem]
        rcases eq_or_lt_of_le hTb with heq_b | hgt_b
        · have hset : {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧
              unitDS (-1) T q ∈ condSet disk (-1) τ} = Ioo 0 (2 * π) ×ˢ ({0} : Set ℝ) := by
            ext q; simp only [mem_prod, mem_singleton_iff]
            refine and_congr_right fun _ => ?_
            rw [condSet_disk_iff (by norm_num) (unitDS_det hT q) hτ1, unitDS_frob hT q]
            have hT4 : 0 < T ^ 2 + 4 := by positivity
            exact ⟨fun h => by nlinarith [sq_nonneg q.2], fun h => by rw [h]; linarith⟩
          rw [hset, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]; simp
        · have hset : {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧
              unitDS (-1) T q ∈ condSet disk (-1) τ} = ∅ := by
            ext q; simp only [mem_empty_iff_false, iff_false]
            rintro ⟨-, hq⟩
            rw [condSet_disk_iff (by norm_num) (unitDS_det hT q) hτ1, unitDS_frob hT q] at hq
            linarith [show 0 ≤ (T ^ 2 + 4) * q.2 ^ 2 by positivity]
          rw [hset, measure_empty, mul_zero]
    rw [hU, hcongr]
    have hmul : (∫⁻ T in Ioo (-b) b, ENNReal.ofReal (2 * π * √(b ^ 2 - T ^ 2))) =
        ENNReal.ofReal (2 * π) * ∫⁻ T in Ioo (-b) b, ENNReal.ofReal √(b ^ 2 - T ^ 2) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ =>
        ENNReal.ofReal_mul (by positivity)
    rw [hmul, (semicircle_lintegral hb.le).1, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have h1 := setLIntegral_congr_fun (μ := volume) measurableSet_Ioo fun τ (hτ : τ ∈ Ioo 1 lam) =>
    show ENNReal.ofReal τ⁻¹ * (∫⁻ T in {T : ℝ | 0 < T ^ 2 - 4 * (-1 : ℝ)},
        ENNReal.ofReal (√(T ^ 2 - 4 * (-1)) / 2) *
          volume {q : ℝ × ℝ | q.1 ∈ Ioo 0 (2 * π) ∧ unitDS (-1) T q ∈ condSet disk (-1) τ}) =
      ENNReal.ofReal (τ⁻¹ * (π ^ 2 * (τ - τ⁻¹) ^ 2)) by
      rw [href_val τ hτ, ← ENNReal.ofReal_mul (inv_nonneg.mpr (zero_lt_one.trans hτ.1).le)]
  rw [h1, (tau_disk_lintegral hlam).1]

/-- Exact `GL(2, ℝ)` Haar measure of the unit disk:
`ρ(disk, λ) = 4 π² (λ² - λ⁻² - 4 log λ)` for `λ ≥ 1`. -/
theorem rho_disk (lam : ℝ) (hlam : 1 ≤ lam) :
    rho disk lam =
      ENNReal.ofReal (4 * π ^ 2 * (lam ^ 2 - (lam ^ 2)⁻¹ - 4 * Real.log lam)) := by
  have hnn : 0 ≤ 2 * π ^ 2 * (lam ^ 2 - (lam ^ 2)⁻¹ - 4 * Real.log lam) :=
    mul_nonneg (by positivity) (tau_disk_lintegral hlam).2
  rw [rho_eq_rhoPos_add_rhoNeg, rhoPos_disk lam hlam, rhoNeg_disk lam hlam,
    ← ENNReal.ofReal_add hnn hnn]
  congr 1; ring

/-- Every origin-centered ellipse `S(disk)` (`S ∈ GL(2, ℝ)`) attains the exact maximum
`4 π² (λ² - λ⁻² - 4 log λ)` for `λ ≥ 1`. -/
theorem rho_ellipse (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.det ≠ 0)
    (lam : ℝ) (hlam : 1 ≤ lam) :
    rho (S.mulVec '' disk) lam =
      ENNReal.ofReal (4 * π ^ 2 * (lam ^ 2 - (lam ^ 2)⁻¹ - 4 * Real.log lam)) := by
  rw [rho_linear_image disk S hS lam, rho_disk lam hlam]

/-- **Main Theorem (MathOverflow 160754, Question 3)**: among all compact convex bodies `K ⊆ ℝ²`
containing the origin in their interior, the closed Euclidean unit disk (and hence every
origin-centered ellipse) maximizes the `GL(2, ℝ)` Haar measure `ρ(K, λ)` for every `λ ≥ 1`. -/
theorem mathoverflow_160754 :
    ∀ (K : Set (Fin 2 → ℝ)), Convex ℝ K → IsCompact K → (0 : Fin 2 → ℝ) ∈ interior K →
      ∀ lam : ℝ, 1 ≤ lam → rho K lam ≤ rho disk lam := by
  intro K hconv hcomp h0 lam hlam
  rw [rho_eq_rhoPos_add_rhoNeg K lam, rho_eq_rhoPos_add_rhoNeg disk lam]
  exact add_le_add (rhoPos_le K hconv hcomp h0 lam hlam) (rhoNeg_le K hconv hcomp h0 lam hlam)

end Mathoverflow160754


end

set_option linter.hashCommand false in
/--
info: 'Mathoverflow160754.mathoverflow_160754' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow160754.mathoverflow_160754

set_option linter.hashCommand false in
/--
info: 'Mathoverflow160754.rhoPos_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow160754.rhoPos_le

set_option linter.hashCommand false in
/--
info: 'Mathoverflow160754.rhoNeg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow160754.rhoNeg_le

set_option linter.hashCommand false in
/--
info: 'Mathoverflow160754.rho_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow160754.rho_disk

set_option linter.hashCommand false in
/--
info: 'Mathoverflow160754.rhoPos_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow160754.rhoPos_disk

set_option linter.hashCommand false in
/--
info: 'Mathoverflow160754.rhoNeg_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow160754.rhoNeg_disk

set_option linter.hashCommand false in
/--
info: 'Mathoverflow160754.rho_linear_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow160754.rho_linear_image

set_option linter.hashCommand false in
/--
info: 'Mathoverflow160754.rhoPos_linear_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow160754.rhoPos_linear_image

set_option linter.hashCommand false in
/--
info: 'Mathoverflow160754.rhoNeg_linear_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow160754.rhoNeg_linear_image

set_option linter.hashCommand false in
/--
info: 'Mathoverflow160754.rho_ellipse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow160754.rho_ellipse

set_option linter.hashCommand false in
/--
info: 'Mathoverflow160754.de_sitter_slab_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow160754.de_sitter_slab_ineq

set_option linter.hashCommand false in
/--
info: 'Mathoverflow160754.de_sitter_slab_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow160754.de_sitter_slab_disk

set_option linter.hashCommand false in
/--
info: 'Mathoverflow160754.circle_cotangent_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow160754.circle_cotangent_ineq

set_option linter.hashCommand false in
/--
info: 'Mathoverflow160754.hyperbolic_isodiametric_2d' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow160754.hyperbolic_isodiametric_2d

set_option linter.hashCommand false in
/--
info: 'Mathoverflow160754.hypArea_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow160754.hypArea_disk
