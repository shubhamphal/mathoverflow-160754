module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Ellipses maximize the Haar measure of almost-symmetries in dimension 2

This file resolves Question 3 of Juan-Carlos Alvarez Paiva's MathOverflow post #160754
("An affine invariant of convex bodies", March 2014): for every compact convex body
`K ⊆ ℝ²` containing the origin in its interior and every `λ ≥ 1`, letting
`R(K, λ) = {A ∈ GL(2, ℝ) : λ⁻¹ • K ⊆ A(K) ⊆ λ • K}` and
`ρ(K, λ) = ∫⁻_{R(K, λ)} |det A|⁻² dA`, one has `ρ(K, λ) ≤ ρ(D, λ)`, where `D` is the
closed Euclidean unit disk (and, by `GL(2, ℝ)` invariance, every origin-centered ellipse
attains equality). Moreover, `ρ(D, λ) = 4 π² (λ² - λ⁻² - 4 log λ)` and the inequality
holds separately on the orientation-preserving and orientation-reversing components of
`GL(2, ℝ)`.

The proof combines:
1. A self-contained proof of the 2D origin-symmetric Blaschke-Santalo inequality
   (via Meyer-Pajor Steiner symmetrization and Ball's Prekopa-Leindler argument) and a
   resulting sharp Ermakov-Pinney integral inequality `∫₀^π √(1 + ψ''/ψ) ≤ π`.
2. A sharp circle-cotangent inequality proved via `SL(2, ℝ)` monodromy of a periodic
   Riccati equation together with the Ermakov-Pinney bound, yielding a standalone sharp
   2D de Sitter slab inequality: any measurable `F ⊆ dS²` with pairwise Lorentz inner
   products `|⟨w, w'⟩_{2,1}| ≤ 1 + 2 H²` has invariant measure at most `4 π H`.
3. A self-contained proof of Schmidt's 2D hyperbolic isodiametric inequality via
   horocyclic Steiner symmetrization in two orthogonal directions fixing `i ∈ ℍ²`.
4. Origin-symmetrization `K_s = K ∩ (-K)`, radial/layer-cake reduction to the
   condition-number sublevel sets `{B ∈ SL±(2, ℝ) : M_K(B) M_K(B⁻¹) ≤ τ²}`, and a
   trace-fiber disintegration of `GL(2, ℝ)` Haar measure reducing elliptic fibers to
   the hyperbolic isodiametric inequality and hyperbolic/reflection fibers to the
   de Sitter slab inequality.
-/

@[expose] public section

namespace Mathoverflow160754

open MeasureTheory Metric Set Filter Real
open scoped Pointwise ENNReal Topology Matrix

/-! ### Part I: 2D symmetric Blaschke-Santalo and Ermakov-Pinney inequalities -/

/-- One-dimensional Brunn-Minkowski inequality for nonempty compact subsets of `ℝ`. -/
private lemma brunn_minkowski_compact_1d {A B : Set ℝ}
    (hAc : IsCompact A) (hBc : IsCompact B) (hAn : A.Nonempty) (hBn : B.Nonempty) :
    volume A + volume B ≤ volume (A + B) := by
  let a1 : ℝ := sSup A
  let b0 : ℝ := sInf B
  have ha1 : a1 ∈ A := hAc.sSup_mem hAn
  have hb0 : b0 ∈ B := hBc.sInf_mem hBn
  let S1 : Set ℝ := (fun x => x + b0) '' A
  let S2 : Set ℝ := (fun y => a1 + y) '' B
  have hsub : S1 ∪ (S2 \ {a1 + b0}) ⊆ A + B := by
    rintro z (⟨x, hx, rfl⟩ | ⟨⟨y, hy, rfl⟩, -⟩)
    · exact Set.add_mem_add hx hb0
    · exact Set.add_mem_add ha1 hy
  have hdisj : Disjoint S1 (S2 \ {a1 + b0}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨⟨y, hy, heq⟩, hne⟩
    apply hne
    have hxa : x ≤ a1 := le_csSup hAc.bddAbove hx
    have hby : b0 ≤ y := csInf_le hBc.bddBelow hy
    have heq' : a1 + y = x + b0 := heq
    rw [Set.mem_singleton_iff]
    linarith
  have hm2 : MeasurableSet (S2 \ {a1 + b0}) :=
    (hBc.image (continuous_const.add continuous_id)).isClosed.measurableSet.diff
      (measurableSet_singleton _)
  have hv1 : volume S1 = volume A := by
    simp [S1, image_add_right, measure_preimage_add_right]
  have hv2 : volume (S2 \ {a1 + b0}) = volume B := by
    rw [measure_sdiff_null Real.volume_singleton]
    have : S2 = (fun y => a1 + y) '' B := rfl
    rw [this, image_add_left, measure_preimage_add]
  calc volume A + volume B
      = volume S1 + volume (S2 \ {a1 + b0}) := by rw [hv1, hv2]
    _ = volume (S1 ∪ (S2 \ {a1 + b0})) := (measure_union hdisj hm2).symm
    _ ≤ volume (A + B) := measure_mono hsub

/-- Midpoint Brunn-Minkowski inequality for nonempty measurable subsets of `ℝ`. -/
private lemma volume_midpoint_ge {A B C : Set ℝ}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hsub : ∀ x ∈ A, ∀ y ∈ B, (x + y) / 2 ∈ C) :
    (volume A + volume B) / 2 ≤ volume C := by
  have hcompact : ∀ KA KB : Set ℝ, IsCompact KA → IsCompact KB →
      KA.Nonempty → KB.Nonempty → KA ⊆ A → KB ⊆ B →
      (volume KA + volume KB) / 2 ≤ volume C := by
    intro KA KB hKAc hKBc hKAn hKBn hKAs hKBs
    have hmid : (2⁻¹ : ℝ) • (KA + KB) ⊆ C := by
      rintro _ ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      change (2⁻¹ : ℝ) * (x + y) ∈ C
      rw [show (2⁻¹ : ℝ) * (x + y) = (x + y) / 2 by ring]
      exact hsub x (hKAs hx) y (hKBs hy)
    have hbm := brunn_minkowski_compact_1d hKAc hKBc hKAn hKBn
    have hsmul : volume ((2⁻¹ : ℝ) • (KA + KB)) = volume (KA + KB) / 2 := by
      rw [Measure.addHaar_smul volume (2⁻¹ : ℝ) (KA + KB), abs_of_pos (by norm_num)]
      have h2 : ENNReal.ofReal (2⁻¹ : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      rw [Module.finrank_self, pow_one, h2, ENNReal.div_eq_inv_mul]
    calc (volume KA + volume KB) / 2
        ≤ volume (KA + KB) / 2 := ENNReal.div_le_div_right hbm 2
      _ = volume ((2⁻¹ : ℝ) • (KA + KB)) := hsmul.symm
      _ ≤ volume C := measure_mono hmid
  obtain ⟨x0, hx0⟩ := hAn
  obtain ⟨y0, hy0⟩ := hBn
  have hA_fix : ∀ KB : Set ℝ, IsCompact KB → KB.Nonempty → KB ⊆ B →
      volume A + volume KB ≤ 2 * volume C := by
    intro KB hKBc hKBn hKBs
    have hstep : ∀ u < volume A, u + volume KB ≤ 2 * volume C := by
      intro u hu
      obtain ⟨KA, hKAs, hKAc, huKA⟩ := hAm.exists_lt_isCompact hu
      have h1 := hcompact (insert x0 KA) KB (hKAc.insert x0) hKBc (insert_nonempty _ _) hKBn
        (insert_subset hx0 hKAs) hKBs
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_comm] at h1
      exact (add_le_add_left (huKA.le.trans (measure_mono (subset_insert x0 KA))) _).trans h1
    by_cases hA0 : volume A = 0
    · rw [hA0, zero_add]
      have h1 := hcompact {x0} KB isCompact_singleton hKBc (singleton_nonempty x0) hKBn
        (singleton_subset_iff.mpr hx0) hKBs
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_comm] at h1
      simpa using h1
    · have hne : Nonempty {u : ℝ≥0∞ // u < volume A} := ⟨⟨0, pos_iff_ne_zero.mpr hA0⟩⟩
      have hAeq : volume A = ⨆ u : {u : ℝ≥0∞ // u < volume A}, u.1 :=
        le_antisymm (le_of_forall_lt fun u hu =>
          lt_of_lt_of_le (exists_between hu).choose_spec.1
            (le_iSup (fun s : {u // u < volume A} => s.1)
              ⟨_, (exists_between hu).choose_spec.2⟩))
          (iSup_le fun u => u.2.le)
      rw [hAeq, ENNReal.iSup_add]
      exact iSup_le fun u => hstep u.1 u.2
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
  by_cases hB0 : volume B = 0
  · rw [hB0, add_zero]
    simpa using hA_fix {y0} isCompact_singleton (singleton_nonempty y0)
      (singleton_subset_iff.mpr hy0)
  · have hne : Nonempty {v : ℝ≥0∞ // v < volume B} := ⟨⟨0, pos_iff_ne_zero.mpr hB0⟩⟩
    have hBeq : volume B = ⨆ v : {v : ℝ≥0∞ // v < volume B}, v.1 :=
      le_antisymm (le_of_forall_lt fun v hv =>
        lt_of_lt_of_le (exists_between hv).choose_spec.1
          (le_iSup (fun s : {v // v < volume B} => s.1)
            ⟨_, (exists_between hv).choose_spec.2⟩))
        (iSup_le fun v => v.2.le)
    rw [hBeq, ENNReal.add_iSup]
    refine iSup_le fun v => ?_
    obtain ⟨KB, hKBs, hKBc, hvKB⟩ := hBm.exists_lt_isCompact v.2
    exact (add_le_add_right (hvKB.le.trans (measure_mono (subset_insert y0 KB))) _).trans
      (hA_fix (insert y0 KB) (hKBc.insert y0) (insert_nonempty _ _) (insert_subset hy0 hKBs))

/-- Midpoint 1D Prekopa-Leindler inequality for bounded nonnegative measurable functions. -/
private lemma prekopa_leindler_1d {f g h : ℝ → ℝ}
    (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) (hh0 : ∀ z, 0 ≤ h z)
    (hfb : BddAbove (range f)) (hgb : BddAbove (range g))
    (hfg : ∀ x y, f x * g y ≤ h ((x + y) / 2) ^ 2) :
    (∫⁻ x, ENNReal.ofReal (f x)) * (∫⁻ y, ENNReal.ofReal (g y)) ≤
      (∫⁻ z, ENNReal.ofReal (h z)) ^ 2 := by
  let Mf : ℝ := sSup (range f)
  let Mg : ℝ := sSup (range g)
  by_cases hMf0 : Mf ≤ 0
  · have hf_zero : ∀ x, f x = 0 := fun x =>
      le_antisymm ((le_csSup hfb (mem_range_self x)).trans hMf0) (hf0 x)
    simp [hf_zero]
  by_cases hMg0 : Mg ≤ 0
  · have hg_zero : ∀ y, g y = 0 := fun y =>
      le_antisymm ((le_csSup hgb (mem_range_self y)).trans hMg0) (hg0 y)
    simp [hg_zero]
  have hMf0' : 0 < Mf := not_le.mp hMf0
  have hMg0' : 0 < Mg := not_le.mp hMg0
  clear hMf0 hMg0; rename' hMf0' => hMf0, hMg0' => hMg0
  let F : ℝ → ℝ := fun x => f x / Mf
  let G : ℝ → ℝ := fun y => g y / Mg
  let S : ℝ := √(Mf * Mg)
  have hS : 0 < S := Real.sqrt_pos.mpr (mul_pos hMf0 hMg0)
  let H : ℝ → ℝ := fun z => h z / S
  have hlayer : ∀ u : ℝ → ℝ, Measurable u → (∀ x, 0 ≤ u x) →
      ∫⁻ x, ENNReal.ofReal (u x) = ∫⁻ t in Ioi (0 : ℝ), volume {x | t ≤ u x} := by
    intro u hum hu0
    exact lintegral_eq_lintegral_meas_le volume (Eventually.of_forall hu0) hum.aemeasurable
  have hsub_meas : ∀ t ∈ Ioo (0 : ℝ) 1,
      (volume {x | t ≤ F x} + volume {y | t ≤ G y}) / 2 ≤ volume {z | t ≤ H z} := by
    intro t ⟨ht0, ht1⟩
    have hFn : {x | t ≤ F x}.Nonempty := by
      have : t * Mf < Mf := mul_lt_of_lt_one_left hMf0 ht1
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty f) this
      exact ⟨x, (le_div_iff₀ hMf0).mpr hx.le⟩
    have hGn : {y | t ≤ G y}.Nonempty := by
      have : t * Mg < Mg := mul_lt_of_lt_one_left hMg0 ht1
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (range_nonempty g) this
      exact ⟨y, (le_div_iff₀ hMg0).mpr hy.le⟩
    apply volume_midpoint_ge (measurableSet_le measurable_const (hfm.div_const Mf))
      (measurableSet_le measurable_const (hgm.div_const Mg)) hFn hGn
    intro x hx y hy
    change t ≤ h ((x + y) / 2) / S
    rw [le_div_iff₀ hS]
    have hx' : t * Mf ≤ f x := (le_div_iff₀ hMf0).mp hx
    have hy' : t * Mg ≤ g y := (le_div_iff₀ hMg0).mp hy
    have hprod : (t * S) ^ 2 ≤ h ((x + y) / 2) ^ 2 := by
      calc (t * S) ^ 2 = t ^ 2 * (Mf * Mg) := by
            rw [mul_pow, Real.sq_sqrt (mul_pos hMf0 hMg0).le]
        _ = (t * Mf) * (t * Mg) := by ring
        _ ≤ f x * g y := mul_le_mul hx' hy' (mul_nonneg ht0.le hMg0.le) (hf0 x)
        _ ≤ h ((x + y) / 2) ^ 2 := hfg x y
    exact le_of_sq_le_sq hprod (hh0 _)
  have hF_le1 : ∀ x, F x ≤ 1 := fun x =>
    (div_le_one hMf0).mpr (le_csSup hfb (mem_range_self x))
  have hG_le1 : ∀ y, G y ≤ 1 := fun y =>
    (div_le_one hMg0).mpr (le_csSup hgb (mem_range_self y))
  have hF_int : ∫⁻ x, ENNReal.ofReal (F x) =
      ∫⁻ t in Ioo (0 : ℝ) 1, volume {x | t ≤ F x} := by
    rw [hlayer F (hfm.div_const _) (fun x => div_nonneg (hf0 x) hMf0.le)]
    have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      constructor
      · exact fun ht => if h1 : t < 1 then Or.inl ⟨ht, h1⟩ else Or.inr (le_of_not_gt h1)
      · rintro (⟨ht, -⟩ | h1)
        · exact ht
        · linarith
    rw [hsplit,
      lintegral_union measurableSet_Ici (disjoint_left.mpr fun t h1 h2 =>
        by change 0 < t ∧ t < 1 at h1; change 1 ≤ t at h2; linarith)]
    have hzero : ∫⁻ t in Ici (1 : ℝ), volume {x | t ≤ F x} = 0 := by
      have : ∫⁻ t in Ioi (1 : ℝ), volume {x | t ≤ F x} = 0 := by
        apply setLIntegral_eq_zero measurableSet_Ioi
        intro t ht
        have hemp : {x | t ≤ F x} = ∅ := by
          ext x; simp only [Set.mem_ofPred, mem_empty_iff_false, iff_false, not_le]
          exact (hF_le1 x).trans_lt ht
        simp [hemp]
      rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    rw [hzero, add_zero]
  have hG_int : ∫⁻ y, ENNReal.ofReal (G y) =
      ∫⁻ t in Ioo (0 : ℝ) 1, volume {y | t ≤ G y} := by
    rw [hlayer G (hgm.div_const _) (fun y => div_nonneg (hg0 y) hMg0.le)]
    have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      constructor
      · exact fun ht => if h1 : t < 1 then Or.inl ⟨ht, h1⟩ else Or.inr (le_of_not_gt h1)
      · rintro (⟨ht, -⟩ | h1)
        · exact ht
        · linarith
    rw [hsplit,
      lintegral_union measurableSet_Ici (disjoint_left.mpr fun t h1 h2 =>
        by change 0 < t ∧ t < 1 at h1; change 1 ≤ t at h2; linarith),
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have hzero : ∫⁻ t in Ioi (1 : ℝ), volume {y | t ≤ G y} = 0 := by
      apply setLIntegral_eq_zero measurableSet_Ioi
      intro t ht
      have hemp : {y | t ≤ G y} = ∅ := by
        ext y; simp only [Set.mem_ofPred, mem_empty_iff_false, iff_false, not_le]
        exact (hG_le1 y).trans_lt ht
      simp [hemp]
    rw [hzero, add_zero]
  clear hF_le1 hG_le1; have hH_ge : ∫⁻ t in Ioo (0 : ℝ) 1, volume {z | t ≤ H z} ≤
      ∫⁻ z, ENNReal.ofReal (H z) := by
    rw [hlayer H (hhm.div_const _) (fun z => div_nonneg (hh0 z) hS.le)]
    exact lintegral_mono_set Ioo_subset_Ioi_self
  have hsum : (∫⁻ x, ENNReal.ofReal (F x)) + (∫⁻ y, ENNReal.ofReal (G y)) ≤
      2 * ∫⁻ z, ENNReal.ofReal (H z) := by
    rw [hF_int, hG_int]
    have hmeasF : Measurable (fun t : ℝ => volume {x | t ≤ F x}) :=
      Antitone.measurable fun a b hab => measure_mono fun x hx => hab.trans hx
    have hmeasG : Measurable (fun t : ℝ => volume {y | t ≤ G y}) :=
      Antitone.measurable fun a b hab => measure_mono fun y hy => hab.trans hy
    rw [← lintegral_add_left hmeasF]
    calc ∫⁻ t in Ioo (0 : ℝ) 1, (volume {x | t ≤ F x} + volume {y | t ≤ G y})
        ≤ ∫⁻ t in Ioo (0 : ℝ) 1, 2 * volume {z | t ≤ H z} := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro t ht
          have := hsub_meas t ht
          rwa [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            mul_comm] at this
      _ = 2 * ∫⁻ t in Ioo (0 : ℝ) 1, volume {z | t ≤ H z} := lintegral_const_mul' 2 _ (by simp)
      _ ≤ 2 * ∫⁻ z, ENNReal.ofReal (H z) := mul_le_mul_right hH_ge 2
  -- Apply ENNReal AM-GM `4 * a * b ≤ (a + b) ^ 2` and rescale out `Mf, Mg, S`.
  clear hlayer hsub_meas; have hamgm : ∀ a b : ℝ≥0∞, 4 * (a * b) ≤ (a + b) ^ 2 := by
    intro a b
    by_cases ha : a = ⊤
    · subst ha
      by_cases hb : b = 0
      · simp [hb]
      · simp [sq]
    by_cases hb : b = ⊤
    · subst hb
      by_cases ha0 : a = 0
      · simp [ha0]
      · simp [sq]
    lift a to NNReal using ha
    lift b to NNReal using hb
    have : 4 * (a.1 * b.1) ≤ (a.1 + b.1) ^ 2 := by nlinarith [sq_nonneg (a.1 - b.1)]
    have hnn : (4 : NNReal) * (a * b) ≤ (a + b) ^ 2 := by exact_mod_cast this
    exact_mod_cast hnn
  let If := ∫⁻ x, ENNReal.ofReal (f x)
  let Ig := ∫⁻ y, ENNReal.ofReal (g y)
  let Ih := ∫⁻ z, ENNReal.ofReal (h z)
  have hF_eq : ∫⁻ x, ENNReal.ofReal (F x) = ENNReal.ofReal Mf⁻¹ * If := by
    simp_rw [F, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hMf0.le)]
    exact lintegral_const_mul _ hfm.ennreal_ofReal
  have hG_eq : ∫⁻ y, ENNReal.ofReal (G y) = ENNReal.ofReal Mg⁻¹ * Ig := by
    simp_rw [G, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hMg0.le)]
    exact lintegral_const_mul _ hgm.ennreal_ofReal
  have hH_eq : ∫⁻ z, ENNReal.ofReal (H z) = ENNReal.ofReal S⁻¹ * Ih := by
    simp_rw [H, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hS.le)]
    exact lintegral_const_mul _ hhm.ennreal_ofReal
  rw [hF_eq, hG_eq, hH_eq] at hsum
  have h4 := (hamgm (ENNReal.ofReal Mf⁻¹ * If) (ENNReal.ofReal Mg⁻¹ * Ig)).trans
    (pow_le_pow_left' hsum 2)
  have hc_eq : ENNReal.ofReal Mf⁻¹ * ENNReal.ofReal Mg⁻¹ = (ENNReal.ofReal S⁻¹) ^ 2 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hMf0.le), sq,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hS.le)]
    congr 1
    rw [← mul_inv, ← mul_inv, ← sq, Real.sq_sqrt (mul_pos hMf0 hMg0).le]
  let c : ℝ≥0∞ := 4 * (ENNReal.ofReal S⁻¹) ^ 2
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero (by norm_num) (pow_ne_zero 2 ?_)
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr hS)).ne'
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hmul : c * (If * Ig) ≤ c * (Ih ^ 2) := by
    have hL : c * (If * Ig) =
        4 * ((ENNReal.ofReal Mf⁻¹ * If) * (ENNReal.ofReal Mg⁻¹ * Ig)) := by
      simp only [c, ← hc_eq]; ring
    have hR : c * (Ih ^ 2) = (2 * (ENNReal.ofReal S⁻¹ * Ih)) ^ 2 := by
      simp only [c]; ring
    rw [hL, hR]; exact h4
  exact (ENNReal.mul_le_mul_iff_right hc0 hct).mp hmul

/-- Midpoint 2D Prekopa-Leindler inequality for bounded nonnegative measurable functions. -/
private lemma prekopa_leindler_2d {f g h : ℝ × ℝ → ℝ}
    (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    (hf0 : ∀ p, 0 ≤ f p) (hg0 : ∀ q, 0 ≤ g q) (hh0 : ∀ r, 0 ≤ h r)
    (hfb : BddAbove (range f)) (hgb : BddAbove (range g)) (hhb : BddAbove (range h))
    (hsupp : ∃ R : ℝ, ∀ r, R < |r.2| → h r = 0)
    (hfg : ∀ p q, f p * g q ≤ h ((p.1 + q.1) / 2, (p.2 + q.2) / 2) ^ 2) :
    (∫⁻ p, ENNReal.ofReal (f p)) * (∫⁻ q, ENNReal.ofReal (g q)) ≤
      (∫⁻ r, ENNReal.ofReal (h r)) ^ 2 := by
  obtain ⟨Mf, hMf⟩ := hfb
  obtain ⟨Mg, hMg⟩ := hgb
  obtain ⟨Mh, hMh⟩ := hhb
  obtain ⟨R, hR⟩ := hsupp
  let R' : ℝ := max R 0 + 1
  let F1 : ℝ → ℝ≥0∞ := fun x => ∫⁻ y, ENNReal.ofReal (f (x, y))
  let G1 : ℝ → ℝ≥0∞ := fun u => ∫⁻ v, ENNReal.ofReal (g (u, v))
  let H1 : ℝ → ℝ≥0∞ := fun w => ∫⁻ z, ENNReal.ofReal (h (w, z))
  have hH1_bdd : ∀ w, H1 w ≤ ENNReal.ofReal (2 * R' * max Mh 0) := by
    intro w
    have hle : ∀ z : ℝ, ENNReal.ofReal (h (w, z)) ≤
        (Icc (-R') R').indicator (fun _ => ENNReal.ofReal (max Mh 0)) z := by
      intro z
      by_cases hz : z ∈ Icc (-R') R'
      · rw [indicator_of_mem hz]
        exact ENNReal.ofReal_le_ofReal ((hMh (mem_range_self (w, z))).trans (le_max_left _ _))
      · rw [indicator_of_notMem hz]
        have habs : R < |z| := by
          rw [mem_Icc, not_and_or] at hz
          rw [lt_abs]
          rcases hz with h1 | h2
          · right; linarith [le_max_left R 0, le_max_right R 0]
          · left; linarith [le_max_left R 0, le_max_right R 0]
        simp [hR (w, z) habs]
    calc H1 w ≤ ∫⁻ z, (Icc (-R') R').indicator (fun _ => ENNReal.ofReal (max Mh 0)) z :=
          lintegral_mono hle
      _ = ENNReal.ofReal (max Mh 0) * volume (Icc (-R') R') :=
          lintegral_indicator_const measurableSet_Icc _
      _ = ENNReal.ofReal (2 * R' * max Mh 0) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (le_max_right _ _)]
          congr 1; ring
  have h1d : ∀ x u : ℝ, F1 x * G1 u ≤ H1 ((x + u) / 2) ^ 2 := fun x u =>
    prekopa_leindler_1d
      (hfm.comp (measurable_const.prodMk measurable_id))
      (hgm.comp (measurable_const.prodMk measurable_id))
      (hhm.comp (measurable_const.prodMk measurable_id))
      (fun y => hf0 (x, y)) (fun v => hg0 (u, v)) (fun z => hh0 ((x + u) / 2, z))
      ⟨Mf, by rintro _ ⟨y, rfl⟩; exact hMf (mem_range_self _)⟩
      ⟨Mg, by rintro _ ⟨v, rfl⟩; exact hMg (mem_range_self _)⟩
      (fun y v => hfg (x, y) (u, v))
  have hH1_ne_top : ∀ w, H1 w ≠ ⊤ := fun w =>
    ((hH1_bdd w).trans_lt ENNReal.ofReal_lt_top).ne
  by_cases hG_all0 : ∀ u, G1 u = 0
  · have : ∫⁻ q, ENNReal.ofReal (g q) = 0 := by
      rw [Measure.volume_eq_prod, lintegral_prod _ hgm.ennreal_ofReal.aemeasurable];
      simp [G1, hG_all0]
    simp [this]
  by_cases hF_all0 : ∀ x, F1 x = 0
  · have : ∫⁻ p, ENNReal.ofReal (f p) = 0 := by
      rw [Measure.volume_eq_prod, lintegral_prod _ hfm.ennreal_ofReal.aemeasurable];
      simp [F1, hF_all0]
    simp [this]
  obtain ⟨u0, hu0⟩ := not_forall.mp hG_all0
  obtain ⟨x0, hx0⟩ := not_forall.mp hF_all0
  have hF1_fin : ∀ x, F1 x ≠ ⊤ := fun x hx => by
    have := h1d x u0
    rw [hx, ENNReal.top_mul hu0] at this
    exact (ENNReal.pow_ne_top (hH1_ne_top _)) (top_unique this)
  have hG1_fin : ∀ u, G1 u ≠ ⊤ := fun u hu => by
    have := h1d x0 u
    rw [hu, ENNReal.mul_top hx0] at this
    exact (ENNReal.pow_ne_top (hH1_ne_top _)) (top_unique this)
  -- Pick `u1` with `0 < G1 u1` and `x1` with `0 < F1 x1` to deduce boundedness of `toReal`.
  let C : ℝ := 2 * R' * max Mh 0
  have hC0 : 0 ≤ C := by positivity
  have hF1_bdd : BddAbove (range fun x => (F1 x).toReal) := by
    have hpos : 0 < (G1 u0).toReal := ENNReal.toReal_pos hu0 (hG1_fin u0)
    refine ⟨C ^ 2 / (G1 u0).toReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [le_div_iff₀ hpos]
    have hle := (h1d x u0).trans (pow_le_pow_left' (hH1_bdd _) 2)
    have htr := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hC0] at htr
  have hG1_bdd : BddAbove (range fun u => (G1 u).toReal) := by
    have hpos : 0 < (F1 x0).toReal := ENNReal.toReal_pos hx0 (hF1_fin x0)
    refine ⟨C ^ 2 / (F1 x0).toReal, ?_⟩
    rintro _ ⟨u, rfl⟩
    rw [le_div_iff₀ hpos]
    have hle := (h1d x0 u).trans (pow_le_pow_left' (hH1_bdd _) 2)
    have htr := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hC0, mul_comm] at htr
    exact htr
  have hpl := prekopa_leindler_1d
    (hfm.ennreal_ofReal.lintegral_prod_right'.ennreal_toReal)
    (hgm.ennreal_ofReal.lintegral_prod_right'.ennreal_toReal)
    (hhm.ennreal_ofReal.lintegral_prod_right'.ennreal_toReal)
    (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg)
    hF1_bdd hG1_bdd
    (fun x u => by
      have htr := ENNReal.toReal_mono (ENNReal.pow_ne_top (hH1_ne_top _)) (h1d x u)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_pow] at htr)
  have hpl' : (∫⁻ x, F1 x) * (∫⁻ u, G1 u) ≤ (∫⁻ w, H1 w) ^ 2 := by
    convert hpl using 2 <;> [refine lintegral_congr fun x =>
      (ENNReal.ofReal_toReal (hF1_fin x)).symm;
      refine lintegral_congr fun u => (ENNReal.ofReal_toReal (hG1_fin u)).symm;
      refine lintegral_congr fun w => (ENNReal.ofReal_toReal (hH1_ne_top w)).symm]
  clear hpl; rename' hpl' => hpl
  rwa [Measure.volume_eq_prod, lintegral_prod _ hfm.ennreal_ofReal.aemeasurable,
    lintegral_prod _ hgm.ennreal_ofReal.aemeasurable,
      lintegral_prod _ hhm.ennreal_ofReal.aemeasurable]

/-- Polar body of a subset of `ℝ × ℝ`. -/
private def polar2 (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {y | ∀ x ∈ K, x.1 * y.1 + x.2 * y.2 ≤ 1}

private lemma isClosed_polar2 (K : Set (ℝ × ℝ)) : IsClosed (polar2 K) := by
  have : polar2 K = ⋂ x ∈ K, {y : ℝ × ℝ | x.1 * y.1 + x.2 * y.2 ≤ 1} := by
    ext y; simp [polar2]
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_le (by fun_prop) continuous_const

private lemma isCompact_polar2 {K : Set (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hball : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 ≤ r ^ 2 → x ∈ K) :
    IsCompact (polar2 K) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_polar2 K) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨r⁻¹, fun y hy => ?_⟩
  have h1 : |y.1| ≤ r⁻¹ := by
    have hp := hy (r, 0) (hball _ (by dsimp; nlinarith))
    have hm := hy (-r, 0) (hball _ (by dsimp; nlinarith))
    rw [abs_le, inv_eq_one_div, ← neg_div, div_le_iff₀ hr, le_div_iff₀ hr]
    exact ⟨by dsimp at hm; linarith, by dsimp at hp; linarith⟩
  have h2 : |y.2| ≤ r⁻¹ := by
    have hp := hy (0, r) (hball _ (by dsimp; nlinarith))
    have hm := hy (0, -r) (hball _ (by dsimp; nlinarith))
    rw [abs_le, inv_eq_one_div, ← neg_div, div_le_iff₀ hr, le_div_iff₀ hr]
    exact ⟨by dsimp at hm; linarith, by dsimp at hp; linarith⟩
  rw [Prod.norm_def]
  exact max_le h1 h2

open Classical in
/-- Positive-quadrant log change of variables `∫_{(0,∞)² ∩ S} dx dy = ∫ e^{s+t} 1_S(e^s,e^t)`. -/
private lemma volume_pos_quadrant_eq_exp_lintegral {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S) :
    volume (S ∩ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
        (if (Real.exp p.1, Real.exp p.2) ∈ S then Real.exp (p.1 + p.2) else 0) := by
  classical
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => (Real.exp p.1, Real.exp p.2)
  have hφ_inj : InjOn φ univ := by
    rintro ⟨s1, t1⟩ _ ⟨s2, t2⟩ _ h
    simp only [φ, Prod.mk.injEq, Real.exp_eq_exp] at h
    exact Prod.ext h.1 h.2
  have hφ_img : φ '' (φ ⁻¹' S) = S ∩ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
    ext ⟨x, y⟩
    simp only [φ, mem_image, mem_preimage, Prod.exists, Prod.mk.injEq, mem_inter_iff,
      Set.mem_ofPred]
    constructor
    · rintro ⟨s, t, hs, rfl, rfl⟩
      exact ⟨hs, Real.exp_pos s, Real.exp_pos t⟩
    · rintro ⟨hxy, hx, hy⟩
      refine ⟨Real.log x, Real.log y, ?_, Real.exp_log hx, Real.exp_log hy⟩
      rwa [Real.exp_log hx, Real.exp_log hy]
  let dφ : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Real.exp p.1, (0 : ℝ)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((0 : ℝ), Real.exp p.2)
  have hdet : ∀ p : ℝ × ℝ, HasFDerivAt φ (dφ p) p := by
    intro p
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => Real.exp q.1)
        (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (Real.hasDerivAt_exp p.1).comp_hasFDerivAt p
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => Real.exp q.2)
        (Real.exp p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (Real.hasDerivAt_exp p.2).comp_hasFDerivAt p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    exact (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun q => by ext <;> simp [dφ,
      mul_comm])
  have hdet_val : ∀ p : ℝ × ℝ, |(dφ p).det| = Real.exp (p.1 + p.2) := by
    intro p
    let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
      Module.Basis.ofEquivFun
        { toFun := fun q i => if i = 0 then q.1 else q.2
          invFun := fun f => (f 0, f 1)
          left_inv := fun q => by simp
          right_inv := fun f => by ext i; fin_cases i <;> simp
          map_add' := fun q1 q2 => by ext i; fin_cases i <;> simp
          map_smul' := fun c q => by ext i; fin_cases i <;> simp }
    change |(dφ p).toLinearMap.det| = Real.exp (p.1 + p.2)
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix b b (dφ p).toLinearMap 0 0 = Real.exp p.1 := by
      simp [dφ, b, LinearMap.toMatrix_apply]
    have h01 : LinearMap.toMatrix b b (dφ p).toLinearMap 0 1 = 0 := by
      simp [dφ, b, LinearMap.toMatrix_apply]
    have h10 : LinearMap.toMatrix b b (dφ p).toLinearMap 1 0 = 0 := by
      simp [dφ, b, LinearMap.toMatrix_apply]
    have h11 : LinearMap.toMatrix b b (dφ p).toLinearMap 1 1 = Real.exp p.2 := by
      simp [dφ, b, LinearMap.toMatrix_apply]
    rw [h00, h01, h10, h11, mul_zero, sub_zero, ← Real.exp_add, abs_of_pos (Real.exp_pos _)]
  have hφm : Measurable φ := by fun_prop
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hSm.preimage hφm)
    (fun p _ => (hdet p).hasFDerivWithinAt) (hφ_inj.mono (subset_univ _))
    (fun _ => (1 : ℝ≥0∞))
  rw [setLIntegral_one, hφ_img] at hcov
  rw [hcov]
  simp_rw [mul_one, hdet_val]
  rw [← lintegral_indicator (hSm.preimage hφm)]
  refine lintegral_congr fun p => ?_
  by_cases hp : φ p ∈ S <;> simp [φ, hp]

/-- Volume of the closed Euclidean unit disk in `ℝ × ℝ` is `π`. -/
private lemma volume_unit_disk_prod :
    volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} = ENNReal.ofReal π := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const |>.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, volume {y : ℝ | x ^ 2 + y ^ 2 ≤ 1} =
      ENNReal.ofReal (if |x| ≤ 1 then 2 * √(1 - x ^ 2) else 0) := by
    intro x
    by_cases hx : |x| ≤ 1
    · have h1 : 0 ≤ 1 - x ^ 2 := by
        have := sq_abs x
        nlinarith [abs_nonneg x]
      have heq : {y : ℝ | x ^ 2 + y ^ 2 ≤ 1} = Icc (-√(1 - x ^ 2)) (√(1 - x ^ 2)) := by
        ext y; simp only [Set.mem_ofPred, mem_Icc]
        constructor
        · intro hy
          have hysq : |y| ≤ √(1 - x ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by linarith)
          exact abs_le.mp hysq
        · intro hy
          have : y ^ 2 ≤ 1 - x ^ 2 := by
            rw [← Real.sq_sqrt h1]
            nlinarith [Real.sqrt_nonneg (1 - x ^ 2)]
          linarith
      rw [heq, Real.volume_Icc, if_pos hx]; congr 1; ring
    · have hemp : {y : ℝ | x ^ 2 + y ^ 2 ≤ 1} = ∅ := by
        ext y; simp only [Set.mem_ofPred, mem_empty_iff_false, iff_false, not_le]
        have : 1 < x ^ 2 := by
          rw [not_le] at hx
          have := sq_abs x
          nlinarith [abs_nonneg x]
        nlinarith [sq_nonneg y]
      rw [hemp, measure_empty, if_neg hx, ENNReal.ofReal_zero]
  rw [show (∫⁻ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1})) =
    ∫⁻ x : ℝ, ENNReal.ofReal (if |x| ≤ 1 then 2 * √(1 - x ^ 2) else 0) from lintegral_congr hslice]
  have hint : Integrable (fun x : ℝ => if |x| ≤ 1 then 2 * √(1 - x ^ 2) else 0) := by
    have hcont : ContinuousOn (fun x : ℝ => 2 * √(1 - x ^ 2)) (Icc (-1) 1) := by fun_prop
    have heq : (fun x : ℝ => if |x| ≤ 1 then 2 * √(1 - x ^ 2) else 0) =
        (Icc (-1 : ℝ) 1).indicator (fun x => 2 * √(1 - x ^ 2)) := by
      ext x; by_cases hx : |x| ≤ 1
      · have hm : x ∈ Icc (-1 : ℝ) 1 := abs_le.mp hx
        simp [hx, indicator_of_mem hm]
      · have hm : x ∉ Icc (-1 : ℝ) 1 := fun h => hx (abs_le.mpr h)
        simp [hx, indicator_of_notMem hm]
    rw [heq]
    exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => by dsimp only; split_ifs <;> positivity)]
  congr 1
  have heq : (∫ x : ℝ, if |x| ≤ 1 then 2 * √(1 - x ^ 2) else 0) =
      ∫ x in (-1 : ℝ)..1, 2 * √(1 - x ^ 2) := by
    have h1 : (fun x : ℝ => if |x| ≤ 1 then 2 * √(1 - x ^ 2) else 0) =
        (Icc (-1 : ℝ) 1).indicator (fun x => 2 * √(1 - x ^ 2)) := by
      ext x; by_cases hx : |x| ≤ 1
      · have hm : x ∈ Icc (-1 : ℝ) 1 := abs_le.mp hx
        simp [hx, indicator_of_mem hm]
      · have hm : x ∉ Icc (-1 : ℝ) 1 := fun h => hx (abs_le.mpr h)
        simp [hx, indicator_of_notMem hm]
    rw [h1, integral_indicator measurableSet_Icc,
      intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [heq, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]; ring

/-- For an unconditional measurable set `S ⊆ ℝ × ℝ`, its measure is 4 times its positive-quadrant
measure. -/
private lemma volume_unconditional_eq_four_mul {S : Set (ℝ × ℝ)}
    (hSm : MeasurableSet S)
    (hunc : ∀ p : ℝ × ℝ, p ∈ S ↔ (|p.1|, |p.2|) ∈ S) :
    volume S = 4 * volume (S ∩ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) := by
  let Qpp := S ∩ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
  let Qnp := S ∩ {p : ℝ × ℝ | p.1 < 0 ∧ 0 < p.2}
  let Qpn := S ∩ {p : ℝ × ℝ | 0 < p.1 ∧ p.2 < 0}
  let Qnn := S ∩ {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0}
  let axes : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ univ ∪ univ ×ˢ ({0} : Set ℝ)
  have haxes0 : volume axes = 0 := by
    refine measure_union_null ?_ ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
    · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  have hdiff : S \ axes = Qpp ∪ Qnp ∪ Qpn ∪ Qnn := by
    ext ⟨x, y⟩
    simp only [axes, Qpp, Qnp, Qpn, Qnn, Set.mem_sdiff, mem_union, mem_prod, mem_singleton_iff,
      mem_univ, and_true, true_and, not_or, mem_inter_iff, Set.mem_ofPred]
    constructor
    · rintro ⟨hs, hx, hy⟩
      rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
      · exact Or.inr ⟨hs, hx', hy'⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hs, hx', hy'⟩))
      · exact Or.inl (Or.inr ⟨hs, hx', hy'⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨hs, hx', hy'⟩))
    · rintro (((⟨hs, hx, hy⟩ | ⟨hs, hx, hy⟩) | ⟨hs, hx, hy⟩) | ⟨hs, hx, hy⟩) <;>
        exact ⟨hs, by linarith, by linarith⟩
  have hnull_union : ∀ (A B : Set (ℝ × ℝ)) (O : Set (ℝ × ℝ)),
      IsOpen O → B ⊆ O → Disjoint A O → volume (A ∪ B) = volume A + volume B := by
    intro A B O hO hBO hAO
    have := measure_inter_add_sdiff₀ (μ := volume) (A ∪ B) hO.measurableSet.nullMeasurableSet
    have hint : (A ∪ B) ∩ O = B := by
      ext p; simp only [mem_inter_iff, mem_union]
      exact ⟨fun ⟨h, hOp⟩ => h.elim (fun hA => (hAO.le_bot ⟨hA, hOp⟩).elim) id,
        fun hB => ⟨Or.inr hB, hBO hB⟩⟩
    have hdif : (A ∪ B) \ O = A := by
      ext p; simp only [Set.mem_sdiff, mem_union]
      exact ⟨fun ⟨h, hnO⟩ => h.elim id (fun hB => (hnO (hBO hB)).elim),
        fun hA => ⟨Or.inl hA, fun hOp => hAO.le_bot ⟨hA, hOp⟩⟩⟩
    rw [hint, hdif, add_comm] at this
    exact this.symm
  have h1 : volume (Qpp ∪ Qnp ∪ Qpn ∪ Qnn) =
      volume Qpp + volume Qnp + volume Qpn + volume Qnn := by
    rw [hnull_union (Qpp ∪ Qnp ∪ Qpn) Qnn {p | p.1 < 0 ∧ p.2 < 0}
      (isOpen_lt continuous_fst continuous_const |>.inter
        (isOpen_lt continuous_snd continuous_const))
      inter_subset_right
      (disjoint_left.mpr fun p hp ⟨h1, h2⟩ => by
        rcases hp with ((⟨-, a, b⟩ | ⟨-, a, b⟩) | ⟨-, a, b⟩) <;> linarith)]
    rw [hnull_union (Qpp ∪ Qnp) Qpn {p | 0 < p.1 ∧ p.2 < 0}
      (isOpen_lt continuous_const continuous_fst |>.inter
        (isOpen_lt continuous_snd continuous_const))
      inter_subset_right
      (disjoint_left.mpr fun p hp ⟨h1, h2⟩ => by
        rcases hp with (⟨-, a, b⟩ | ⟨-, a, b⟩) <;> linarith)]
    rw [hnull_union Qpp Qnp {p | p.1 < 0 ∧ 0 < p.2}
      (isOpen_lt continuous_fst continuous_const |>.inter
        (isOpen_lt continuous_const continuous_snd))
      inter_subset_right
      (disjoint_left.mpr fun p hp ⟨h1, h2⟩ => by rcases hp with ⟨-, a, b⟩; linarith)]
  have hQppm : MeasurableSet Qpp :=
    hSm.inter ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)).measurableSet
  have hmp_np : volume Qnp = volume Qpp := by
    have heq : Qnp = (Prod.map Neg.neg id) ⁻¹' Qpp := by
      ext ⟨x, y⟩;
      simp only [Qnp, Qpp, mem_inter_iff, Set.mem_ofPred, mem_preimage, Prod.map_apply, id_eq]
      constructor
      · rintro ⟨hs, hx, hy⟩
        refine ⟨(hunc (-x, y)).mpr ?_, by linarith, hy⟩
        simpa [abs_neg] using (hunc (x, y)).mp hs
      · rintro ⟨hs, hx, hy⟩
        refine ⟨(hunc (x, y)).mpr ?_, by linarith, hy⟩
        simpa [abs_neg] using (hunc (-x, y)).mp hs
    rw [heq, Measure.volume_eq_prod]
    exact ((Measure.measurePreserving_neg volume).prod
      (MeasurePreserving.id volume)).measure_preimage hQppm.nullMeasurableSet
  have hmp_pn : volume Qpn = volume Qpp := by
    have heq : Qpn = (Prod.map id Neg.neg) ⁻¹' Qpp := by
      ext ⟨x, y⟩;
      simp only [Qpn, Qpp, mem_inter_iff, Set.mem_ofPred, mem_preimage, Prod.map_apply, id_eq]
      constructor
      · rintro ⟨hs, hx, hy⟩
        refine ⟨(hunc (x, -y)).mpr ?_, hx, by linarith⟩
        simpa [abs_neg] using (hunc (x, y)).mp hs
      · rintro ⟨hs, hx, hy⟩
        refine ⟨(hunc (x, y)).mpr ?_, hx, by linarith⟩
        simpa [abs_neg] using (hunc (x, -y)).mp hs
    rw [heq, Measure.volume_eq_prod]
    exact ((MeasurePreserving.id volume).prod
      (Measure.measurePreserving_neg volume)).measure_preimage hQppm.nullMeasurableSet
  have hmp_nn : volume Qnn = volume Qpp := by
    have heq : Qnn = (Prod.map Neg.neg Neg.neg) ⁻¹' Qpp := by
      ext ⟨x, y⟩; simp only [Qnn, Qpp, mem_inter_iff, Set.mem_ofPred, mem_preimage, Prod.map_apply]
      constructor
      · rintro ⟨hs, hx, hy⟩
        refine ⟨(hunc (-x, -y)).mpr ?_, by linarith, by linarith⟩
        simpa [abs_neg] using (hunc (x, y)).mp hs
      · rintro ⟨hs, hx, hy⟩
        refine ⟨(hunc (x, y)).mpr ?_, by linarith, by linarith⟩
        simpa [abs_neg] using (hunc (-x, -y)).mp hs
    rw [heq, Measure.volume_eq_prod]
    exact ((Measure.measurePreserving_neg volume).prod
      (Measure.measurePreserving_neg volume)).measure_preimage hQppm.nullMeasurableSet
  rw [← measure_sdiff_null haxes0, hdiff, h1, hmp_np, hmp_pn, hmp_nn]
  ring

/-- 2D Blaschke-Santalo inequality for unconditional compact bodies (Ball's proof). -/
private lemma unconditional_mahler_2d {K : Set (ℝ × ℝ)}
    (hKc : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hball : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 ≤ r ^ 2 → x ∈ K)
    (hunc : ∀ p : ℝ × ℝ, p ∈ K ↔ (|p.1|, |p.2|) ∈ K) :
    volume K * volume (polar2 K) ≤ ENNReal.ofReal (π ^ 2) := by
  have hPc : IsCompact (polar2 K) := isCompact_polar2 hr hball
  have hPunc : ∀ q : ℝ × ℝ, q ∈ polar2 K ↔ (|q.1|, |q.2|) ∈ polar2 K := by
    intro ⟨u, v⟩
    constructor
    · intro hq ⟨x, y⟩ hxy
      have h1 := hq (|x|, |y|) ((hunc (x, y)).mp hxy)
      have h2 := hq (-|x|, |y|) ((hunc (-|x|, |y|)).mpr (by simpa using (hunc (x, y)).mp hxy))
      have h3 := hq (|x|, -|y|) ((hunc (|x|, -|y|)).mpr (by simpa using (hunc (x, y)).mp hxy))
      have h4 := hq (-|x|, -|y|) ((hunc (-|x|, -|y|)).mpr (by simpa using (hunc (x, y)).mp hxy))
      have hx : x * |u| ≤ |x| * |u| := mul_le_mul_of_nonneg_right (le_abs_self x) (abs_nonneg u)
      have hy : y * |v| ≤ |y| * |v| := mul_le_mul_of_nonneg_right (le_abs_self y) (abs_nonneg v)
      have h5 : |x| * |u| + |y| * |v| ≤ 1 := by
        rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
        · simpa [abs_of_nonneg hu, abs_of_nonneg hv] using h1
        · simpa [abs_of_nonneg hu, abs_of_nonpos hv] using h3
        · simpa [abs_of_nonpos hu, abs_of_nonneg hv] using h2
        · simpa [abs_of_nonpos hu, abs_of_nonpos hv] using h4
      linarith
    · intro hq ⟨x, y⟩ hxy
      have h1 := hq (|x|, |y|) ((hunc (x, y)).mp hxy)
      have hx : x * u ≤ |x| * |u| := by rw [← abs_mul]; exact le_abs_self _
      have hy : y * v ≤ |y| * |v| := by rw [← abs_mul]; exact le_abs_self _
      linarith
  let D : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}
  have hDm : MeasurableSet D := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hDunc : ∀ p : ℝ × ℝ, p ∈ D ↔ (|p.1|, |p.2|) ∈ D := fun p => by simp [D]
  classical
  let f : ℝ × ℝ → ℝ := fun p =>
    if (Real.exp p.1, Real.exp p.2) ∈ K then Real.exp (p.1 + p.2) else 0
  let g : ℝ × ℝ → ℝ := fun q =>
    if (Real.exp q.1, Real.exp q.2) ∈ polar2 K then Real.exp (q.1 + q.2) else 0
  let h : ℝ × ℝ → ℝ := fun z => if (Real.exp z.1, Real.exp z.2) ∈ D then Real.exp (z.1 + z.2) else 0
  obtain ⟨RK, hRK⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
  obtain ⟨RP, hRP⟩ := isBounded_iff_forall_norm_le.mp hPc.isBounded
  have hfb : BddAbove (range f) := by
    refine ⟨(max RK 0) ^ 2, ?_⟩
    rintro _ ⟨p, rfl⟩
    dsimp only [f]
    split_ifs with hp
    · have hn := hRK _ hp
      rw [Prod.norm_def] at hn
      have h1 : Real.exp p.1 ≤ max RK 0 :=
        ((le_abs_self _).trans ((le_max_left _ _).trans hn)).trans (le_max_left _ _)
      have h2 : Real.exp p.2 ≤ max RK 0 :=
        ((le_abs_self _).trans ((le_max_right _ _).trans hn)).trans (le_max_left _ _)
      rw [Real.exp_add, sq]
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (le_max_right _ _)
    · positivity
  have hgb : BddAbove (range g) := by
    refine ⟨(max RP 0) ^ 2, ?_⟩
    rintro _ ⟨q, rfl⟩
    dsimp only [g]
    split_ifs with hq
    · have hn := hRP _ hq
      rw [Prod.norm_def] at hn
      have h1 : Real.exp q.1 ≤ max RP 0 :=
        ((le_abs_self _).trans ((le_max_left _ _).trans hn)).trans (le_max_left _ _)
      have h2 : Real.exp q.2 ≤ max RP 0 :=
        ((le_abs_self _).trans ((le_max_right _ _).trans hn)).trans (le_max_left _ _)
      rw [Real.exp_add, sq]
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (le_max_right _ _)
    · positivity
  have hhb : BddAbove (range h) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only [h]
    split_ifs with hz
    · change Real.exp z.1 ^ 2 + Real.exp z.2 ^ 2 ≤ 1 at hz
      rw [Real.exp_add]
      nlinarith [Real.exp_pos z.1, Real.exp_pos z.2]
    · norm_num
  -- Apply Prekopa-Leindler with vertical truncation `|z.2| ≤ N`, then pass `N → ∞`.
  have hpl_trunc : ∀ N : ℕ,
      (∫⁻ p, ENNReal.ofReal (if -(N : ℝ) ≤ p.2 then f p else 0)) *
      (∫⁻ q, ENNReal.ofReal (if -(N : ℝ) ≤ q.2 then g q else 0)) ≤
      (∫⁻ z, ENNReal.ofReal (h z)) ^ 2 := by
    intro N
    let fN : ℝ × ℝ → ℝ := fun p => if -(N : ℝ) ≤ p.2 then f p else 0
    let gN : ℝ × ℝ → ℝ := fun q => if -(N : ℝ) ≤ q.2 then g q else 0
    let hN : ℝ × ℝ → ℝ := fun z => if -(N : ℝ) ≤ z.2 then h z else 0
    have hfm : Measurable f := Measurable.ite
      (hKc.isClosed.measurableSet.preimage (by fun_prop)) (by fun_prop) measurable_const
    have hgm : Measurable g := Measurable.ite
      (hPc.isClosed.measurableSet.preimage (by fun_prop)) (by fun_prop) measurable_const
    have hhm : Measurable h := Measurable.ite
      (hDm.preimage (by fun_prop)) (by fun_prop) measurable_const
    have hcond : MeasurableSet {p : ℝ × ℝ | -(N : ℝ) ≤ p.2} :=
      measurableSet_le measurable_const measurable_snd
    obtain ⟨Mf, hMf⟩ := hfb
    obtain ⟨Mg, hMg⟩ := hgb
    obtain ⟨Mh, hMh⟩ := hhb
    have hstep := prekopa_leindler_2d
      (f := fN) (g := gN) (h := hN)
      (Measurable.ite hcond hfm measurable_const)
      (Measurable.ite hcond hgm measurable_const)
      (Measurable.ite hcond hhm measurable_const)
      (fun p => by dsimp [fN, f]; split_ifs <;> positivity)
      (fun q => by dsimp [gN, g]; split_ifs <;> positivity)
      (fun z => by dsimp [hN, h]; split_ifs <;> positivity)
      ⟨max Mf 0, by
        rintro _ ⟨p, rfl⟩; by_cases hc : -(N : ℝ) ≤ p.2
        · dsimp only [fN]; rw [if_pos hc]; exact (hMf (mem_range_self p)).trans (le_max_left _ _)
        · dsimp only [fN]; rw [if_neg hc]; exact le_max_right _ _⟩
      ⟨max Mg 0, by
        rintro _ ⟨q, rfl⟩; by_cases hc : -(N : ℝ) ≤ q.2
        · dsimp only [gN]; rw [if_pos hc]; exact (hMg (mem_range_self q)).trans (le_max_left _ _)
        · dsimp only [gN]; rw [if_neg hc]; exact le_max_right _ _⟩
      ⟨max Mh 0, by
        rintro _ ⟨z, rfl⟩; by_cases hc : -(N : ℝ) ≤ z.2
        · dsimp only [hN]; rw [if_pos hc]; exact (hMh (mem_range_self z)).trans (le_max_left _ _)
        · dsimp only [hN]; rw [if_neg hc]; exact le_max_right _ _⟩
      ⟨(N : ℝ) + 1, fun z hz => by
        dsimp only [hN]; by_cases h1 : -(N : ℝ) ≤ z.2
        · rw [if_pos h1]; dsimp only [h]; by_cases h2 : (Real.exp z.1, Real.exp z.2) ∈ D
          · exfalso; change Real.exp z.1 ^ 2 + Real.exp z.2 ^ 2 ≤ 1 at h2
            have : z.2 ≤ 0 :=
              Real.exp_le_one_iff.mp (by nlinarith [Real.exp_pos z.2, sq_nonneg (Real.exp z.1)])
            rw [lt_abs] at hz; rcases hz with a | b <;> linarith
          · rw [if_neg h2]
        · rw [if_neg h1]⟩
      (fun p q => by
        dsimp [fN, gN, hN]
        by_cases hp : -(N : ℝ) ≤ p.2 <;> by_cases hq : -(N : ℝ) ≤ q.2
        · rw [if_pos hp, if_pos hq, if_pos (by linarith)]
          dsimp [f, g, h]
          by_cases hpK : (Real.exp p.1, Real.exp p.2) ∈ K <;>
            by_cases hqP : (Real.exp q.1, Real.exp q.2) ∈ polar2 K
          · rw [if_pos hpK, if_pos hqP]
            have hDmem : (Real.exp ((p.1 + q.1) / 2), Real.exp ((p.2 + q.2) / 2)) ∈ D := by
              change Real.exp ((p.1 + q.1) / 2) ^ 2 + Real.exp ((p.2 + q.2) / 2) ^ 2 ≤ 1
              have h1 : Real.exp ((p.1 + q.1) / 2) ^ 2 = Real.exp p.1 * Real.exp q.1 := by
                rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
              have h2 : Real.exp ((p.2 + q.2) / 2) ^ 2 = Real.exp p.2 * Real.exp q.2 := by
                rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
              rw [h1, h2]
              exact hqP _ hpK
            rw [if_pos hDmem, ← Real.exp_add, ← Real.exp_nat_mul]
            apply le_of_eq; congr 1; ring
          · rw [if_neg hqP, mul_zero]; exact sq_nonneg _
          · rw [if_neg hpK, zero_mul]; exact sq_nonneg _
          · rw [if_neg hpK, zero_mul]; exact sq_nonneg _
        · rw [if_neg hq, mul_zero]; exact sq_nonneg _
        · rw [if_neg hp, zero_mul]; exact sq_nonneg _
        · rw [if_neg hp, zero_mul]; exact sq_nonneg _)
    refine hstep.trans (pow_le_pow_left' (lintegral_mono fun z => ?_) 2)
    dsimp only [hN]; by_cases hc : -(N : ℝ) ≤ z.2
    · rw [if_pos hc]
    · rw [if_neg hc]; exact ENNReal.ofReal_le_ofReal (by dsimp only [h]; split_ifs <;> positivity)
  have hfm : Measurable f := Measurable.ite
    (hKc.isClosed.measurableSet.preimage (by fun_prop)) (by fun_prop) measurable_const
  have hgm : Measurable g := Measurable.ite
    (hPc.isClosed.measurableSet.preimage (by fun_prop)) (by fun_prop) measurable_const
  have hsupF : (⨆ N : ℕ, ∫⁻ p, ENNReal.ofReal (if -(N : ℝ) ≤ p.2 then f p else 0)) =
      ∫⁻ p, ENNReal.ofReal (f p) := by
    rw [← lintegral_iSup
      (fun N => (Measurable.ite (measurableSet_le measurable_const measurable_snd)
        hfm measurable_const).ennreal_ofReal)
      (fun N M hNM p => ENNReal.ofReal_le_ofReal (by
        have hNM' : (N : ℝ) ≤ M := Nat.cast_le.mpr hNM
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; linarith
        · dsimp [f]; split_ifs <;> positivity
        · exact le_rfl))]
    refine lintegral_congr fun p => ?_
    apply le_antisymm
    · refine iSup_le fun N => ENNReal.ofReal_le_ofReal ?_
      split_ifs
      · exact le_rfl
      · dsimp [f]; split_ifs <;> positivity
    · obtain ⟨N, hN⟩ := exists_nat_ge (-p.2)
      exact le_trans (by rw [if_pos (by linarith : -(N : ℝ) ≤ p.2)])
        (le_iSup (fun k : ℕ => ENNReal.ofReal (if -(k : ℝ) ≤ p.2 then f p else 0)) N)
  have hsupG : (⨆ N : ℕ, ∫⁻ q, ENNReal.ofReal (if -(N : ℝ) ≤ q.2 then g q else 0)) =
      ∫⁻ q, ENNReal.ofReal (g q) := by
    rw [← lintegral_iSup
      (fun N => (Measurable.ite (measurableSet_le measurable_const measurable_snd)
        hgm measurable_const).ennreal_ofReal)
      (fun N M hNM q => ENNReal.ofReal_le_ofReal (by
        have hNM' : (N : ℝ) ≤ M := Nat.cast_le.mpr hNM
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; linarith
        · dsimp [g]; split_ifs <;> positivity
        · exact le_rfl))]
    refine lintegral_congr fun q => ?_
    apply le_antisymm
    · refine iSup_le fun N => ENNReal.ofReal_le_ofReal ?_
      split_ifs
      · exact le_rfl
      · dsimp [g]; split_ifs <;> positivity
    · obtain ⟨N, hN⟩ := exists_nat_ge (-q.2)
      exact le_trans (by rw [if_pos (by linarith : -(N : ℝ) ≤ q.2)])
        (le_iSup (fun k : ℕ => ENNReal.ofReal (if -(k : ℝ) ≤ q.2 then g q else 0)) N)
  have hpl : (∫⁻ p, ENNReal.ofReal (f p)) * (∫⁻ q, ENNReal.ofReal (g q)) ≤
      (∫⁻ z, ENNReal.ofReal (h z)) ^ 2 := by
    rw [← hsupF, ← hsupG, ENNReal.iSup_mul]
    refine iSup_le fun N => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun M => ?_
    let L := max N M
    have hNL : (N : ℝ) ≤ L := Nat.cast_le.mpr (le_max_left N M)
    have hML : (M : ℝ) ≤ L := Nat.cast_le.mpr (le_max_right N M)
    refine (mul_le_mul (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_)
      (lintegral_mono fun q => ENNReal.ofReal_le_ofReal ?_) bot_le bot_le).trans (hpl_trunc L)
    · by_cases h1 : -(N : ℝ) ≤ p.2
      · rw [if_pos h1, if_pos (by linarith)]
      · rw [if_neg h1]; split_ifs; · dsimp [f]; split_ifs <;> positivity
        · exact le_rfl
    · by_cases h1 : -(M : ℝ) ≤ q.2
      · rw [if_pos h1, if_pos (by linarith)]
      · rw [if_neg h1]; split_ifs; · dsimp [g]; split_ifs <;> positivity
        · exact le_rfl
  rw [volume_unconditional_eq_four_mul hKc.isClosed.measurableSet hunc,
    volume_unconditional_eq_four_mul hPc.isClosed.measurableSet hPunc,
    volume_pos_quadrant_eq_exp_lintegral hKc.isClosed.measurableSet,
    volume_pos_quadrant_eq_exp_lintegral hPc.isClosed.measurableSet]
  clear hpl_trunc hPc hPunc; have hDvol : 4 * (∫⁻ z, ENNReal.ofReal (h z)) = ENNReal.ofReal π := by
    rw [← volume_pos_quadrant_eq_exp_lintegral hDm,
      ← volume_unconditional_eq_four_mul hDm hDunc]
    exact volume_unit_disk_prod
  calc (4 * ∫⁻ p, ENNReal.ofReal (f p)) * (4 * ∫⁻ q, ENNReal.ofReal (g q))
      = 16 * ((∫⁻ p, ENNReal.ofReal (f p)) * (∫⁻ q, ENNReal.ofReal (g q))) := by ring
    _ ≤ 16 * (∫⁻ z, ENNReal.ofReal (h z)) ^ 2 := mul_le_mul_right hpl 16
    _ = (4 * ∫⁻ z, ENNReal.ofReal (h z)) ^ 2 := by ring
    _ = ENNReal.ofReal (π ^ 2) := by
        rw [hDvol, sq, ← ENNReal.ofReal_mul Real.pi_nonneg, ← sq]

/-- Steiner symmetrization of an origin-symmetric compact convex subset of `ℝ × ℝ` in `x`. -/
private def steinerX (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∃ x1 x2 : ℝ, (x1, p.2) ∈ K ∧ (x2, p.2) ∈ K ∧ p.1 = (x1 - x2) / 2}

private lemma steinerX_props {K : Set (ℝ × ℝ)}
    (hKconv : Convex ℝ K) (hKc : IsCompact K) (hKsym : ∀ p ∈ K, -p ∈ K)
    {r : ℝ} (hr : 0 < r) (hball : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 ≤ r ^ 2 → x ∈ K) :
    Convex ℝ (steinerX K) ∧ IsCompact (steinerX K) ∧
      (∀ p ∈ steinerX K, -p ∈ steinerX K) ∧
      (∀ p ∈ steinerX K, (-p.1, p.2) ∈ steinerX K) ∧
      (∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 ≤ r ^ 2 → x ∈ steinerX K) ∧
      volume (steinerX K) = volume K ∧
      volume (polar2 K) ≤ volume (polar2 (steinerX K)) := by
  have hconv : Convex ℝ (steinerX K) := by
    rintro ⟨u1, y1⟩ ⟨a1, b1, ha1, hb1, rfl⟩ ⟨u2, y2⟩ ⟨a2, b2, ha2, hb2, rfl⟩ s t hs ht hst
    refine ⟨s * a1 + t * a2, s * b1 + t * b2, ?_, ?_, by dsimp; ring⟩
    · simpa using hKconv ha1 ha2 hs ht hst
    · simpa using hKconv hb1 hb2 hs ht hst
  have hcomp : IsCompact (steinerX K) := by
    have himg : steinerX K =
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((q.1.1 - q.2.1) / 2, q.1.2)) ''
          ((K ×ˢ K) ∩ {q | q.1.2 = q.2.2}) := by
      ext ⟨u, y⟩
      simp only [steinerX, Set.mem_ofPred, mem_image, mem_inter_iff, mem_prod, Prod.exists,
        Prod.mk.injEq]
      constructor
      · rintro ⟨x1, x2, h1, h2, rfl⟩
        exact ⟨x1, y, x2, y, ⟨⟨h1, h2⟩, rfl⟩, rfl, rfl⟩
      · rintro ⟨x1, y1, x2, y2, ⟨⟨h1, h2⟩, hy⟩, rfl, rfl⟩
        rw [← hy] at h2
        exact ⟨x1, x2, h1, h2, rfl⟩
    rw [himg]
    exact ((hKc.prod hKc).inter_right (isClosed_eq (by fun_prop) (by fun_prop))).image (by fun_prop)
  have hsym : ∀ p ∈ steinerX K, -p ∈ steinerX K := by
    rintro ⟨u, y⟩ ⟨x1, x2, h1, h2, rfl⟩
    exact ⟨-x1, -x2, hKsym _ h1, hKsym _ h2, by dsimp; ring⟩
  have hrefl : ∀ p ∈ steinerX K, (-p.1, p.2) ∈ steinerX K := by
    rintro ⟨u, y⟩ ⟨x1, x2, h1, h2, rfl⟩
    exact ⟨x2, x1, h2, h1, by dsimp; ring⟩
  have hball' : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 ≤ r ^ 2 → x ∈ steinerX K := by
    rintro ⟨x, y⟩ hxy
    exact ⟨x, -x, hball _ hxy, hball _ (by simpa using hxy), by dsimp; ring⟩
  have hvol : volume (steinerX K) = volume K := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hcomp.isClosed.measurableSet,
      Measure.prod_apply_symm hKc.isClosed.measurableSet]
    refine lintegral_congr fun y => ?_
    let Sy : Set ℝ := {x | (x, y) ∈ K}
    by_cases hne : Sy.Nonempty
    · have hSyc : IsCompact Sy :=
        Metric.isCompact_of_isClosed_isBounded
          (hKc.isClosed.preimage (continuous_id.prodMk continuous_const)) <| by
          obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
          refine isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx => ?_⟩
          have := hR (x, y) hx
          rw [Prod.norm_def] at this
          exact (le_max_left _ _).trans this
      have hSyconv : Convex ℝ Sy := fun x1 hx1 x2 hx2 s t hs ht hst => by
        have := hKconv hx1 hx2 hs ht hst
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at this
        have hy : s * y + t * y = y := by linear_combination y * hst
        rw [hy] at this
        exact this
      let a := sInf Sy
      let b := sSup Sy
      have ha : a ∈ Sy := hSyc.sInf_mem hne
      have hb : b ∈ Sy := hSyc.sSup_mem hne
      have hSy_eq : Sy = Icc a b := by
        ext x; constructor
        · intro hx; exact ⟨csInf_le hSyc.bddBelow hx, le_csSup hSyc.bddAbove hx⟩
        · intro hx; exact hSyconv.ordConnected.out ha hb hx
      have hSt_eq : {u | (u, y) ∈ steinerX K} = Icc (-(b - a) / 2) ((b - a) / 2) := by
        ext u; simp only [steinerX, Set.mem_ofPred, mem_Icc]
        constructor
        · rintro ⟨x1, x2, h1, h2, rfl⟩
          have h1' : x1 ∈ Icc a b := hSy_eq ▸ h1
          have h2' : x2 ∈ Icc a b := hSy_eq ▸ h2
          exact ⟨by linarith [h1'.1, h2'.2], by linarith [h1'.2, h2'.1]⟩
        · intro hu
          have hab : a ≤ b := csInf_le hSyc.bddBelow hb
          by_cases hba : a = b
          · have hu0 : u = 0 := by linarith [hu.1, hu.2, hba]
            exact ⟨a, a, ha, ha, by simp [hu0]⟩
          · have hlt : a < b := lt_of_le_of_ne hab hba
            let t : ℝ := (u + (b - a) / 2) / (b - a)
            have ht0 : 0 ≤ t := div_nonneg (by linarith [hu.1]) (by linarith)
            have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hu.2])
            let x1 : ℝ := (1 - t) * a + t * b
            let x2 : ℝ := t * a + (1 - t) * b
            have hx1 : x1 ∈ Sy := by
              rw [hSy_eq]; exact ⟨by nlinarith, by nlinarith⟩
            have hx2 : x2 ∈ Sy := by
              rw [hSy_eq]; exact ⟨by nlinarith, by nlinarith⟩
            refine ⟨x1, x2, hx1, hx2, ?_⟩
            have hne' : b - a ≠ 0 := by linarith
            simp only [x1, x2, t]; field_simp; ring
      change volume {u | (u, y) ∈ steinerX K} = volume Sy
      rw [hSt_eq, hSy_eq, Real.volume_Icc, Real.volume_Icc]
      congr 1; ring
    · have hemp1 : Sy = ∅ := not_nonempty_iff_eq_empty.mp hne
      have hemp2 : {u | (u, y) ∈ steinerX K} = ∅ := by
        ext u; simp only [steinerX, Set.mem_ofPred, mem_empty_iff_false, iff_false]
        rintro ⟨x1, -, h1, -, -⟩; exact hne ⟨x1, h1⟩
      change volume {u | (u, y) ∈ steinerX K} = volume Sy
      rw [hemp1, hemp2]
  have hpol : volume (polar2 K) ≤ volume (polar2 (steinerX K)) := by
    have hPc := isCompact_polar2 hr hball
    have hPsc := isCompact_polar2 hr hball'
    -- Compare vertical fibers `T_A(ξ) = {η | (ξ, η) ∈ polar2 A}`: for every `ξ ∈ ℝ`,
    -- `t1, t2 ∈ T_K(ξ) ⟹ (t1 - t2)/2 ∈ T_{steinerX K}(ξ)`!
    -- Indeed: `(x1, y) · (ξ, t1) ≤ 1` and `(-x2, -y) · (-ξ, t2) ≤ 1` (`(-ξ, t2) ∈ polar2 K`?
    -- Better: `(-x2, -y) · (ξ, t2) ≤ 1` gives `-x2 ξ - y t2 ≤ 1`, adding `x1 ξ + y t1 ≤ 1`
    -- yields `(x1 - x2)/2 * ξ + y * ((t1 - t2)/2) ≤ 1`!! ONE SINGLE LINE, ZERO JACOBIAN!!)
    rw [Measure.volume_eq_prod, Measure.prod_apply hPc.isClosed.measurableSet,
      Measure.prod_apply hPsc.isClosed.measurableSet]
    refine lintegral_mono fun ξ => ?_
    let T1 : Set ℝ := {η | (ξ, η) ∈ polar2 K}
    let T2 : Set ℝ := {η | (ξ, -η) ∈ polar2 K}
    let Qξ : Set ℝ := {η | (ξ, η) ∈ polar2 (steinerX K)}
    change volume T1 ≤ volume Qξ
    by_cases hne : T1.Nonempty
    · obtain ⟨η0, hη0⟩ := hne
      have hsub : ∀ t1 ∈ T1, ∀ t2 ∈ T2, (t1 + t2) / 2 ∈ Qξ := by
        rintro t1 ht1 t2 ht2 ⟨u, y⟩ ⟨x1, x2, hx1, hx2, rfl⟩
        have h1 : x1 * ξ + y * t1 ≤ 1 := ht1 (x1, y) hx1
        have h2 : (-x2) * ξ + (-y) * (-t2) ≤ 1 := ht2 (-(x2, y)) (hKsym _ hx2)
        change (x1 - x2) / 2 * ξ + y * ((t1 + t2) / 2) ≤ 1
        linarith
      have hT1m : MeasurableSet T1 :=
        hPc.isClosed.measurableSet.preimage (measurable_const.prodMk measurable_id)
      have hT2_eq : T2 = (fun t : ℝ => -t) ⁻¹' T1 := rfl
      have hT2m : MeasurableSet T2 := hT1m.preimage measurable_neg
      have hneg0 : -η0 ∈ T2 := by change (ξ, - -η0) ∈ polar2 K; rwa [neg_neg]
      have hmid := volume_midpoint_ge hT1m hT2m ⟨η0, hη0⟩ ⟨-η0, hneg0⟩ hsub
      have hv2 : volume T2 = volume T1 := by
        rw [hT2_eq];
        exact (Measure.measurePreserving_neg volume).measure_preimage hT1m.nullMeasurableSet
      rw [hv2, ← two_mul, mul_comm,
        ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)] at hmid
      exact hmid
    · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
  exact ⟨hconv, hcomp, hsym, hrefl, hball', hvol, hpol⟩

/-- 2D origin-symmetric Blaschke-Santalo inequality: `Area(K) * Area(K°) ≤ π²`. -/
private lemma blaschke_santalo_2d {K : Set (ℝ × ℝ)}
    (hKconv : Convex ℝ K) (hKc : IsCompact K) (hKsym : ∀ p ∈ K, -p ∈ K)
    {r : ℝ} (hr : 0 < r) (hball : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 ≤ r ^ 2 → x ∈ K) :
    volume K * volume (polar2 K) ≤ ENNReal.ofReal (π ^ 2) := by
  obtain ⟨hc1, hk1, hs1, hrefl1, hb1, hv1, hp1⟩ := steinerX_props hKconv hKc hKsym hr hball
  let swap : ℝ × ℝ → ℝ × ℝ := Prod.swap
  let K1' : Set (ℝ × ℝ) := swap ⁻¹' steinerX K
  have hK1'conv : Convex ℝ K1' := by
    intro p hp q hq s t hs ht hst
    exact hc1 hp hq hs ht hst
  have hK1'c : IsCompact K1' := by
    have : K1' = swap '' steinerX K := by ext ⟨x, y⟩; simp [K1', swap]
    rw [this]; exact hk1.image continuous_swap
  have hK1'sym : ∀ p ∈ K1', -p ∈ K1' := fun p hp => hs1 (swap p) hp
  have hK1'b : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 ≤ r ^ 2 → x ∈ K1' := fun x hx =>
    hb1 (swap x) (by dsimp [swap]; linarith)
  obtain ⟨-, hk2, -, hrefl2, hb2, hv2, hp2⟩ :=
    steinerX_props hK1'conv hK1'c hK1'sym hr hK1'b
  have hrefl2_y : ∀ p ∈ steinerX K1', (p.1, -p.2) ∈ steinerX K1' := by
    rintro ⟨u, y⟩ ⟨x1, x2, h1, h2, rfl⟩
    exact ⟨x1, x2, hrefl1 _ h1, hrefl1 _ h2, rfl⟩
  have hunc2 : ∀ p : ℝ × ℝ, p ∈ steinerX K1' ↔ (|p.1|, |p.2|) ∈ steinerX K1' := by
    rintro ⟨u, y⟩
    have hx : ∀ a b : ℝ, (a, b) ∈ steinerX K1' ↔ (|a|, b) ∈ steinerX K1' := by
      intro a b
      rcases le_total 0 a with ha | ha
      · simp [abs_of_nonneg ha]
      · rw [abs_of_nonpos ha]
        exact ⟨fun h => hrefl2 (a, b) h, fun h => by simpa using hrefl2 (-a, b) h⟩
    have hy : ∀ a b : ℝ, (a, b) ∈ steinerX K1' ↔ (a, |b|) ∈ steinerX K1' := by
      intro a b
      rcases le_total 0 b with hb | hb
      · simp [abs_of_nonneg hb]
      · rw [abs_of_nonpos hb]
        exact ⟨fun h => hrefl2_y (a, b) h, fun h => by simpa using hrefl2_y (a, -b) h⟩
    exact (hx u y).trans (hy |u| y)
  have hswap_vol : ∀ S : Set (ℝ × ℝ), MeasurableSet S → volume (swap ⁻¹' S) = volume S :=
    fun S hSm => by
      rw [Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap.measure_preimage hSm.nullMeasurableSet
  have hswap_pol : polar2 K1' = swap ⁻¹' polar2 (steinerX K) := by
    ext ⟨u, v⟩
    simp only [polar2, K1', swap, Set.mem_ofPred, mem_preimage, Prod.swap_prod_mk]
    exact ⟨fun h ⟨x, y⟩ hxy => by have := h (y, x) hxy; dsimp at this ⊢; linarith,
      fun h ⟨x, y⟩ hxy => by have := h (y, x) hxy; dsimp at this ⊢; linarith⟩
  calc volume K * volume (polar2 K)
      ≤ volume (steinerX K) * volume (polar2 (steinerX K)) := by
        rw [hv1]; exact mul_le_mul_right hp1 _
    _ = volume K1' * volume (polar2 K1') := by
        rw [hswap_pol, hswap_vol _ (isClosed_polar2 _).measurableSet,
          hswap_vol _ hk1.isClosed.measurableSet]
    _ ≤ volume (steinerX K1') * volume (polar2 (steinerX K1')) := by
        rw [hv2]; exact mul_le_mul_right hp2 _
    _ ≤ ENNReal.ofReal (π ^ 2) := unconditional_mahler_2d hk2 hr hb2 hunc2

/-- Sharp Ermakov-Pinney inequality deduced from 2D symmetric Blaschke-Santalo:
for every positive `π`-periodic `C²` function `ψ` with `ψ + ψ'' > 0`,
`∫₀^π √(1 + ψ''(u)/ψ(u)) du ≤ π`. -/
private lemma ermakov_pinney_integral_le_pi {ψ ψ' ψ'' : ℝ → ℝ}
    (hper : ∀ u, ψ (u + π) = ψ u)
    (hpos : ∀ u, 0 < ψ u)
    (hd1 : ∀ u, HasDerivAt ψ (ψ' u) u)
    (hd2 : ∀ u, HasDerivAt ψ' (ψ'' u) u)
    (hcont2 : Continuous ψ'')
    (hcurv : ∀ u, 0 < ψ u + ψ'' u) :
    ∫ u in (0 : ℝ)..π, √(1 + ψ'' u / ψ u) ≤ π := by
  have hcont : Continuous ψ :=
    (fun u => (hd1 u).differentiableAt.continuousAt) |> continuous_iff_continuousAt.mpr
  have hcont1 : Continuous ψ' :=
    (fun u => (hd2 u).differentiableAt.continuousAt) |> continuous_iff_continuousAt.mpr
  have hper1 : ∀ u, ψ' (u + π) = ψ' u := fun u => by
    have h1 : HasDerivAt (fun t => ψ (t + π)) (ψ' (u + π)) u :=
      (hd1 (u + π)).comp_add_const u π
    have h2 : HasDerivAt (fun t => ψ (t + π)) (ψ' u) u := by
      simp_rw [hper]; exact hd1 u
    exact h1.unique h2
  have hψ_shift : ∀ (m : ℤ) (s : ℝ), ψ (s + m * π) = ψ s := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro s
      have heq : s + ((n : ℤ) + 1 : ℤ) * π = (s + (n : ℤ) * π) + π := by push_cast; ring
      rw [heq, hper, ih]
    | pred n ih =>
      intro s
      have h1' := hper (s + (-(n : ℝ) - 1) * π)
      have h2' : s + (-(n : ℝ) - 1) * π + π = s + (-(n : ℕ) : ℤ) * π := by push_cast; ring
      rw [h2'] at h1'
      have h3' : s + ((-(n : ℕ) : ℤ) - 1 : ℤ) * π = s + (-(n : ℝ) - 1) * π := by push_cast; ring
      rw [h3', ← h1', ih]
  -- Support inequality via variation of parameters on `g'' + g = ψ'' + ψ > 0`.
  have hvar : ∀ θ u : ℝ,
      ψ u - ψ θ * Real.cos (u - θ) - ψ' θ * Real.sin (u - θ) =
        ∫ t in θ..u, (ψ t + ψ'' t) * Real.sin (u - t) := by
    intro θ u
    let F : ℝ → ℝ := fun t =>
      ψ' t * Real.sin (u - t) + ψ t * Real.cos (u - t)
    have hFd : ∀ t ∈ uIcc θ u, HasDerivAt F ((ψ t + ψ'' t) * Real.sin (u - t)) t := by
      intro t _
      have hsub : HasDerivAt (fun s => u - s) (-1) t :=
        ((hasDerivAt_const t u).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hs : HasDerivAt (fun s => Real.sin (u - s)) (-Real.cos (u - t)) t :=
        ((Real.hasDerivAt_sin (u - t)).comp t hsub).congr_deriv (by ring)
      have hc : HasDerivAt (fun s => Real.cos (u - s)) (Real.sin (u - t)) t :=
        ((Real.hasDerivAt_cos (u - t)).comp t hsub).congr_deriv (by ring)
      exact (((hd2 t).mul hs).add ((hd1 t).mul hc)).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t => (ψ t + ψ'' t) * Real.sin (u - t)) volume θ u :=
      (by fun_prop : Continuous fun t => (ψ t + ψ'' t) * Real.sin (u - t)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hint]
    simp only [F, sub_self, Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_add]
    have hcs : Real.cos (u - θ) = Real.cos (u - θ) := rfl
    ring
  -- Define the origin-symmetric convex body `Ω` with support function `ψ`.
  let Ω : Set (ℝ × ℝ) := {x | ∀ u : ℝ, x.1 * Real.cos u + x.2 * Real.sin u ≤ ψ u}
  let γ : ℝ → ℝ × ℝ := fun θ =>
    (ψ θ * Real.cos θ - ψ' θ * Real.sin θ, ψ θ * Real.sin θ + ψ' θ * Real.cos θ)
  have hsupport : ∀ θ u : ℝ, (γ θ).1 * Real.cos u + (γ θ).2 * Real.sin u ≤ ψ u := by
    intro θ u
    have hdot : (γ θ).1 * Real.cos u + (γ θ).2 * Real.sin u =
        ψ θ * Real.cos (u - θ) + ψ' θ * Real.sin (u - θ) := by
      simp only [γ, Real.cos_sub, Real.sin_sub]; ring
    rw [hdot]
    -- Reduce `u - θ` modulo `π` into `[0, π]`.
    let k : ℤ := ⌊(u - θ) / π⌋
    let u0 : ℝ := u - k * π
    have hψu : ψ u = ψ u0 := by
      have : u = u0 + k * π := by simp [u0]
      conv_lhs => rw [this, hψ_shift]
    have hu0_lo : θ ≤ u0 := by
      have := Int.floor_le ((u - θ) / π)
      have := (le_div_iff₀ Real.pi_pos).mp this
      simp only [u0, k]; linarith
    have hu0_hi : u0 ≤ θ + π := by
      have := (Int.lt_floor_add_one ((u - θ) / π)).le
      have := (div_le_iff₀ Real.pi_pos).mp this
      simp only [u0, k]; linarith
    have hnonneg : 0 ≤ ψ u0 - ψ θ * Real.cos (u0 - θ) - ψ' θ * Real.sin (u0 - θ) := by
      rw [hvar θ u0]
      apply intervalIntegral.integral_nonneg hu0_lo
      intro t ht
      exact mul_nonneg (hcurv t).le (Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.2],
        by linarith [ht.1]⟩)
    have hcos_le : Real.cos (u - θ) * ψ θ + Real.sin (u - θ) * ψ' θ ≤
        ψ θ * Real.cos (u0 - θ) + ψ' θ * Real.sin (u0 - θ) ∨
        ψ θ * Real.cos (u - θ) + ψ' θ * Real.sin (u - θ) =
        -(ψ θ * Real.cos (u0 - θ) + ψ' θ * Real.sin (u0 - θ)) := by
      have hrel : u - θ = (u0 - θ) + k * π := by simp [u0]; ring
      rw [hrel, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
      rcases Int.even_or_odd k with hk | hk
      · rw [hk.neg_one_zpow]; left; linarith
      · rw [hk.neg_one_zpow]; right; ring
    rcases hcos_le with h1 | h2
    · linarith [hψu]
    · -- When `k` is odd, replace `θ` by `θ + π` so `u0 - (θ + π) ∈ [-π, 0]`.
      have hnonneg2 : 0 ≤ ψ u0 - ψ (θ + π) * Real.cos (u0 - (θ + π)) -
          ψ' (θ + π) * Real.sin (u0 - (θ + π)) := by
        rw [hvar (θ + π) u0, intervalIntegral.integral_symm]
        have : -(∫ t in u0..(θ + π), (ψ t + ψ'' t) * Real.sin (u0 - t)) =
            ∫ t in u0..(θ + π), (ψ t + ψ'' t) * Real.sin (t - u0) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [show u0 - t = -(t - u0) by ring, Real.sin_neg]; ring
        rw [this]
        apply intervalIntegral.integral_nonneg hu0_hi
        intro t ht
        exact mul_nonneg (hcurv t).le
          (Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [hper, hper1, show u0 - (θ + π) = (u0 - θ) - π by ring,
        Real.cos_sub_pi, Real.sin_sub_pi] at hnonneg2
      linarith [hψu, h2]
  have hγ_mem : ∀ θ, γ θ ∈ Ω := fun θ u => hsupport θ u
  have hsupport_strict : ∀ θ u : ℝ, θ < u → u < θ + π →
      (γ θ).1 * Real.cos u + (γ θ).2 * Real.sin u < ψ u := by
    intro θ u h1 h2
    have hdot : (γ θ).1 * Real.cos u + (γ θ).2 * Real.sin u =
        ψ θ * Real.cos (u - θ) + ψ' θ * Real.sin (u - θ) := by
      simp only [γ, Real.cos_sub, Real.sin_sub]; ring
    suffices 0 < ψ u - ψ θ * Real.cos (u - θ) - ψ' θ * Real.sin (u - θ) by linarith
    rw [hvar θ u]
    have hmid : (θ + u) / 2 ∈ Icc θ u := ⟨by linarith, by linarith⟩
    exact intervalIntegral.integral_pos h1
      ((by fun_prop : Continuous fun t => (ψ t + ψ'' t) * Real.sin (u - t)).continuousOn)
      (fun t ht => mul_nonneg (hcurv t).le
        (Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.2], by linarith [ht.1]⟩))
      ⟨(θ + u) / 2, hmid, mul_pos (hcurv _)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩
  -- Convexity, compactness, symmetry, and interior ball of `Ω`.
  have hΩconv : Convex ℝ Ω := by
    clear hcont1 hvar hγ_mem; intro x hx y hy s t hs ht hst u
    have h1 := hx u; have h2 := hy u
    calc (s * x.1 + t * y.1) * Real.cos u + (s * x.2 + t * y.2) * Real.sin u
        = s * (x.1 * Real.cos u + x.2 * Real.sin u) +
          t * (y.1 * Real.cos u + y.2 * Real.sin u) := by ring
      _ ≤ s * ψ u + t * ψ u := add_le_add (mul_le_mul_of_nonneg_left h1 hs)
          (mul_le_mul_of_nonneg_left h2 ht)
      _ = ψ u := by linear_combination ψ u * hst
  have hΩc : IsCompact Ω := by
    have hcl : IsClosed Ω := by
      have : Ω = ⋂ u : ℝ, {x : ℝ × ℝ | x.1 * Real.cos u + x.2 * Real.sin u ≤ ψ u} := by
        ext x; simp [Ω]
      rw [this]
      exact isClosed_iInter fun u => isClosed_le (by fun_prop) continuous_const
    refine Metric.isCompact_of_isClosed_isBounded hcl (isBounded_iff_forall_norm_le.mpr ?_)
    refine ⟨max (ψ 0) (ψ (π / 2)), fun x hx => ?_⟩
    have h0 := hx 0; have hpi := hx π
    have h2 := hx (π / 2); have h3 := hx (π / 2 + π)
    rw [hper] at h3
    have h0' := hper 0; rw [zero_add] at h0'
    simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_add_pi, Real.sin_add_pi] at h0 hpi h2 h3
    rw [Prod.norm_def]
    exact max_le ((abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_left _ _))
      ((abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_right _ _))
  have hΩsym : ∀ p ∈ Ω, -p ∈ Ω := by
    clear hcont1 hvar hγ_mem; intro p hp u
    have := hp (u + π)
    rw [Real.cos_add_pi, Real.sin_add_pi, hper] at this
    dsimp; linarith
  obtain ⟨u_min, -, hu_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr Real.pi_nonneg) hcont.continuousOn
  let r0 : ℝ := ψ u_min
  have hr0 : 0 < r0 := hpos u_min
  have hψ_ge : ∀ u, r0 ≤ ψ u := by
    clear hcont1 hvar hγ_mem; intro u
    let k : ℤ := ⌊u / π⌋
    let u0 : ℝ := u - k * π
    have : ψ u = ψ u0 := by conv_lhs => rw [show u = u0 + k * π by simp [u0], hψ_shift]
    rw [this]
    refine hu_min ⟨?_, ?_⟩
    · have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (u / π)); simp only [u0, k]; linarith
    · have := (div_le_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (u / π)).le
      simp only [u0, k]; linarith
  have hΩball : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 ≤ r0 ^ 2 → x ∈ Ω := by
    clear hcont1 hψ_shift hvar hγ_mem; intro x hx u
    have hcs : (x.1 * Real.cos u + x.2 * Real.sin u) ^ 2 ≤ r0 ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq u
      have h2 := sq_nonneg (x.1 * Real.sin u - x.2 * Real.cos u)
      nlinarith
    exact (le_of_sq_le_sq hcs hr0.le).trans (hψ_ge u)
  -- Lower bound `volume Ω ≥ ∫₀^π ψ (ψ + ψ'')` via `(t, θ) ↦ t • γ(θ)` on `(0, 1) × (0, 2π)`.
  have hvolΩ : ENNReal.ofReal (∫ θ in (0 : ℝ)..π, ψ θ * (ψ θ + ψ'' θ)) ≤ volume Ω := by
    clear hcont1 hψ_shift hvar; let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * (γ p.2).1, p.1 * (γ p.2).2)
    let U : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ (Ioo 0 π ∪ Ioo π (2 * π))
    have hUm : MeasurableSet U :=
      measurableSet_Ioo.prod (measurableSet_Ioo.union measurableSet_Ioo)
    have hΦ_sub : Φ '' U ⊆ Ω := by
      rintro _ ⟨⟨t, θ⟩, ⟨⟨ht0, ht1⟩, -⟩, rfl⟩ u
      dsimp only [Φ]
      have h1 := hsupport θ u
      have h2 : 0 < ψ u := hpos u
      calc t * (γ θ).1 * Real.cos u + t * (γ θ).2 * Real.sin u
          = t * ((γ θ).1 * Real.cos u + (γ θ).2 * Real.sin u) := by ring
        _ ≤ t * ψ u := mul_le_mul_of_nonneg_left h1 ht0.le
        _ ≤ 1 * ψ u := mul_le_mul_of_nonneg_right ht1.le h2.le
        _ = ψ u := one_mul _
    have hΦ_inj : InjOn Φ U := by
      rintro ⟨t1, θ1⟩ ⟨⟨ht1, -⟩, hθ1⟩ ⟨t2, θ2⟩ ⟨⟨ht2, -⟩, hθ2⟩ heq
      simp only [Φ, Prod.mk.injEq] at heq
      have hpair1 : t1 * ((γ θ1).1 * Real.cos θ2 + (γ θ1).2 * Real.sin θ2) = t2 * ψ θ2 := by
        calc t1 * ((γ θ1).1 * Real.cos θ2 + (γ θ1).2 * Real.sin θ2)
            = (t1 * (γ θ1).1) * Real.cos θ2 + (t1 * (γ θ1).2) * Real.sin θ2 := by ring
          _ = (t2 * (γ θ2).1) * Real.cos θ2 + (t2 * (γ θ2).2) * Real.sin θ2 := by
              rw [heq.1, heq.2]
          _ = t2 * (ψ θ2 * (Real.cos θ2 ^ 2 + Real.sin θ2 ^ 2)) := by simp only [γ]; ring
          _ = t2 * ψ θ2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hpair2 : t2 * ((γ θ2).1 * Real.cos θ1 + (γ θ2).2 * Real.sin θ1) = t1 * ψ θ1 := by
        calc t2 * ((γ θ2).1 * Real.cos θ1 + (γ θ2).2 * Real.sin θ1)
            = (t2 * (γ θ2).1) * Real.cos θ1 + (t2 * (γ θ2).2) * Real.sin θ1 := by ring
          _ = (t1 * (γ θ1).1) * Real.cos θ1 + (t1 * (γ θ1).2) * Real.sin θ1 := by
              rw [heq.1, heq.2]
          _ = t1 * (ψ θ1 * (Real.cos θ1 ^ 2 + Real.sin θ1 ^ 2)) := by simp only [γ]; ring
          _ = t1 * ψ θ1 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have ht_eq : t1 = t2 := by
        have hle2 : t2 ≤ t1 := by
          have : t2 * ψ θ2 ≤ t1 * ψ θ2 :=
            hpair1 ▸ mul_le_mul_of_nonneg_left (hsupport θ1 θ2) ht1.le
          exact le_of_mul_le_mul_right this (hpos θ2)
        have hle1 : t1 ≤ t2 := by
          have : t1 * ψ θ1 ≤ t2 * ψ θ1 :=
            hpair2 ▸ mul_le_mul_of_nonneg_left (hsupport θ2 θ1) ht2.le
          exact le_of_mul_le_mul_right this (hpos θ1)
        exact le_antisymm hle1 hle2
      subst ht_eq
      refine Prod.ext rfl ?_
      have heq1 : (γ θ1).1 * Real.cos θ2 + (γ θ1).2 * Real.sin θ2 = ψ θ2 :=
        mul_left_cancel₀ ht1.ne' hpair1
      have heq2 : (γ θ2).1 * Real.cos θ1 + (γ θ2).2 * Real.sin θ1 = ψ θ1 :=
        mul_left_cancel₀ ht1.ne' hpair2
      have hnot1 : ¬(θ1 < θ2 ∧ θ2 < θ1 + π) := fun ⟨a, b⟩ =>
        (hsupport_strict θ1 θ2 a b).ne heq1
      have hnot2 : ¬(θ2 < θ1 ∧ θ1 < θ2 + π) := fun ⟨a, b⟩ =>
        (hsupport_strict θ2 θ1 a b).ne heq2
      have hθ1_b : 0 < θ1 ∧ θ1 < 2 * π := by
        rcases hθ1 with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      have hθ2_b : 0 < θ2 ∧ θ2 < 2 * π := by
        rcases hθ2 with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      have hγpi : ∀ s, (γ (s + π)).1 = -(γ s).1 ∧ (γ (s + π)).2 = -(γ s).2 := fun s => by
        simp only [γ, hper, hper1, Real.cos_add_pi, Real.sin_add_pi]
        exact ⟨by ring, by ring⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hge : θ1 + π ≤ θ2 := by by_contra h; exact hnot1 ⟨hlt, not_le.mp h⟩
        rcases eq_or_lt_of_le hge with hpi | hgt_pi
        · subst hpi
          have : (γ θ1).1 * Real.cos (θ1 + π) + (γ θ1).2 * Real.sin (θ1 + π) = -ψ θ1 := by
            simp only [γ, Real.cos_add_pi, Real.sin_add_pi]
            linear_combination -ψ θ1 * Real.cos_sq_add_sin_sq θ1
          rw [this, hper] at heq1
          linarith [hpos θ1]
        · have ⟨ha1, hb1⟩ := hγpi (θ2 - 2 * π)
          have ⟨ha2, hb2⟩ := hγpi (θ2 - π)
          rw [show θ2 - 2 * π + π = θ2 - π by ring] at ha1 hb1
          rw [sub_add_cancel] at ha2 hb2
          have hlt' := hsupport_strict (θ2 - 2 * π) θ1 (by linarith) (by linarith)
          have hsum : (γ (θ2 - 2 * π)).1 * Real.cos θ1 + (γ (θ2 - 2 * π)).2 * Real.sin θ1 =
              ψ θ1 := by rw [← heq2, ha2, hb2, ha1, hb1]; ring
          linarith
      · have hge : θ2 + π ≤ θ1 := by by_contra h; exact hnot2 ⟨hgt, not_le.mp h⟩
        rcases eq_or_lt_of_le hge with hpi | hgt_pi
        · subst hpi
          have : (γ θ2).1 * Real.cos (θ2 + π) + (γ θ2).2 * Real.sin (θ2 + π) = -ψ θ2 := by
            simp only [γ, Real.cos_add_pi, Real.sin_add_pi]
            linear_combination -ψ θ2 * Real.cos_sq_add_sin_sq θ2
          rw [this, hper] at heq2
          linarith [hpos θ2]
        · have ⟨ha1, hb1⟩ := hγpi (θ1 - 2 * π)
          have ⟨ha2, hb2⟩ := hγpi (θ1 - π)
          rw [show θ1 - 2 * π + π = θ1 - π by ring] at ha1 hb1
          rw [sub_add_cancel] at ha2 hb2
          have hlt' := hsupport_strict (θ1 - 2 * π) θ2 (by linarith) (by linarith)
          have hsum : (γ (θ1 - 2 * π)).1 * Real.cos θ2 + (γ (θ1 - 2 * π)).2 * Real.sin θ2 =
              ψ θ2 := by rw [← heq1, ha2, hb2, ha1, hb1]; ring
          linarith
    have hγd : ∀ θ, HasDerivAt (fun s => (γ s).1) (-(ψ θ + ψ'' θ) * Real.sin θ) θ ∧
        HasDerivAt (fun s => (γ s).2) ((ψ θ + ψ'' θ) * Real.cos θ) θ := fun θ => by
      constructor
      · refine (((hd1 θ).mul (Real.hasDerivAt_cos θ)).sub
          ((hd2 θ).mul (Real.hasDerivAt_sin θ))).congr_deriv (by ring)
      · refine (((hd1 θ).mul (Real.hasDerivAt_sin θ)).add
          ((hd2 θ).mul (Real.hasDerivAt_cos θ))).congr_deriv (by ring)
    let dΦ : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (γ p.2) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (p.1 * (-(ψ p.2 + ψ'' p.2) * Real.sin p.2), p.1 * ((ψ p.2 + ψ'' p.2) * Real.cos p.2))
    have hΦd : ∀ p, HasFDerivAt Φ (dΦ p) p := fun p => by
      have hf1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * (γ q.2).1)
          ((γ p.2).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (p.1 * (-(ψ p.2 + ψ'' p.2) * Real.sin p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
          ((hγd p.2).1.comp_hasFDerivAt p
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
          (ContinuousLinearMap.ext fun q => by simp; ring)
      have hf2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * (γ q.2).2)
          ((γ p.2).2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (p.1 * ((ψ p.2 + ψ'' p.2) * Real.cos p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
          ((hγd p.2).2.comp_hasFDerivAt p
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
          (ContinuousLinearMap.ext fun q => by simp; ring)
      exact (hf1.prodMk hf2).congr_fderiv (ContinuousLinearMap.ext fun q => by ext <;> simp [dΦ,
        mul_comm])
    have hdet : ∀ p ∈ U, |(dΦ p).det| = p.1 * (ψ p.2 * (ψ p.2 + ψ'' p.2)) := by
      intro p hp
      let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
        Module.Basis.ofEquivFun
          { toFun := fun q i => if i = 0 then q.1 else q.2
            invFun := fun f => (f 0, f 1)
            left_inv := fun q => by simp
            right_inv := fun f => by ext i; fin_cases i <;> simp
            map_add' := fun q1 q2 => by ext i; fin_cases i <;> simp
            map_smul' := fun c q => by ext i; fin_cases i <;> simp }
      change |(dΦ p).toLinearMap.det| = _
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have h00 : LinearMap.toMatrix b b (dΦ p).toLinearMap 0 0 = (γ p.2).1 := by
        simp [dΦ, b, LinearMap.toMatrix_apply]
      have h10 : LinearMap.toMatrix b b (dΦ p).toLinearMap 1 0 = (γ p.2).2 := by
        simp [dΦ, b, LinearMap.toMatrix_apply]
      have h01 : LinearMap.toMatrix b b (dΦ p).toLinearMap 0 1 =
          p.1 * (-(ψ p.2 + ψ'' p.2) * Real.sin p.2) := by
        simp [dΦ, b, LinearMap.toMatrix_apply]
      have h11 : LinearMap.toMatrix b b (dΦ p).toLinearMap 1 1 =
          p.1 * ((ψ p.2 + ψ'' p.2) * Real.cos p.2) := by
        simp [dΦ, b, LinearMap.toMatrix_apply]
      rw [h00, h01, h10, h11]
      have hval : (γ p.2).1 * (p.1 * ((ψ p.2 + ψ'' p.2) * Real.cos p.2)) -
          p.1 * (-(ψ p.2 + ψ'' p.2) * Real.sin p.2) * (γ p.2).2 =
          p.1 * (ψ p.2 * (ψ p.2 + ψ'' p.2)) := by
        simp only [γ]
        linear_combination p.1 * ψ p.2 * (ψ p.2 + ψ'' p.2) * Real.cos_sq_add_sin_sq p.2
      rw [hval, abs_of_pos (mul_pos hp.1.1 (mul_pos (hpos p.2) (hcurv p.2)))]
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; infer_instance
    have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hUm
      (fun p _ => (hΦd p).hasFDerivWithinAt) hΦ_inj (fun _ => (1 : ℝ≥0∞))
    rw [setLIntegral_one] at hcov
    have hlhs : ∫⁻ p in U, ENNReal.ofReal |(dΦ p).det| * 1 =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..π, ψ θ * (ψ θ + ψ'' θ)) := by
      have hcongr : ∫⁻ p in U, ENNReal.ofReal |(dΦ p).det| * 1 =
          ∫⁻ p in U, ENNReal.ofReal p.1 * ENNReal.ofReal (ψ p.2 * (ψ p.2 + ψ'' p.2)) := by
        refine setLIntegral_congr_fun hUm fun p hp => ?_
        rw [mul_one, hdet p hp, ENNReal.ofReal_mul hp.1.1.le]
      rw [hcongr, Measure.volume_eq_prod]; dsimp only [U]; rw [← Measure.prod_restrict,
        lintegral_prod_mul (f :=
          fun x : ℝ => ENNReal.ofReal x) measurable_id'.ennreal_ofReal.aemeasurable
          (by fun_prop : Measurable fun s => ENNReal.ofReal (ψ s * (ψ s + ψ'' s))).aemeasurable]
      have ht_int : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal t = ENNReal.ofReal (1 / 2) := by
        have hi01 : IntegrableOn (fun r : ℝ => r) (Ioc (0 : ℝ) 1) volume :=
          ((continuous_id' : Continuous fun r : ℝ => r).continuousOn.integrableOn_Icc
            (μ := volume)).mono_set Ioc_subset_Icc_self
        have h1 := ofReal_integral_eq_lintegral_ofReal hi01
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t (ht : t ∈ Ioc (0 : ℝ) 1) => ht.1.le)
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← h1,
          ← intervalIntegral.integral_of_le (by norm_num)]
        simp
      have hper2 : ∀ u, ψ'' (u + π) = ψ'' u := fun u => by
        have h1 : HasDerivAt (fun t => ψ' (t + π)) (ψ'' (u + π)) u :=
          (hd2 (u + π)).comp_add_const u π
        have h2 : HasDerivAt (fun t => ψ' (t + π)) (ψ'' u) u := by
          simp_rw [hper1]; exact hd2 u
        exact h1.unique h2
      let w : ℝ → ℝ := fun θ => ψ θ * (ψ θ + ψ'' θ)
      have hwc : Continuous w := by fun_prop
      have hw0 : ∀ θ, 0 ≤ w θ := fun θ => mul_nonneg (hpos θ).le (hcurv θ).le
      have hθ1 : ∫⁻ θ in Ioo (0 : ℝ) π, ENNReal.ofReal (w θ) =
          ENNReal.ofReal (∫ θ in (0 : ℝ)..π, w θ) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal hwc.integrableOn_Ioc
            (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ => hw0 θ),
          ← intervalIntegral.integral_of_le Real.pi_pos.le]
      have hθ2 : ∫⁻ θ in Ioo π (2 * π), ENNReal.ofReal (w θ) =
          ENNReal.ofReal (∫ θ in (0 : ℝ)..π, w θ) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal hwc.integrableOn_Ioc
            (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ => hw0 θ),
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        congr 1
        have := intervalIntegral.integral_comp_add_right w π (a := 0) (b := π)
        rw [zero_add, ← two_mul] at this
        rw [← this]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [w, hper, hper2]
      have hdisj : Disjoint (Ioo (0 : ℝ) π) (Ioo π (2 * π)) :=
        disjoint_left.mpr fun θ h1 h2 => by linarith [h1.2, h2.1]
      rw [ht_int, lintegral_union measurableSet_Ioo hdisj, hθ1, hθ2]
      have hI0 : 0 ≤ ∫ θ in (0 : ℝ)..π, w θ :=
        intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ => hw0 θ
      rw [← ENNReal.ofReal_add hI0 hI0, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [← hlhs, ← hcov]
    exact measure_mono hΦ_sub
  -- Lower bound `volume (polar2 Ω) ≥ ∫₀^π (ψ θ)⁻²` via polar coordinates `(r, θ) ↦ (r cos θ, r sin
  -- θ)`.
  have hvolP : ENNReal.ofReal (∫ θ in (0 : ℝ)..π, (ψ θ)⁻¹ ^ 2) ≤ volume (polar2 Ω) := by
    clear hcont1 hper1; let Ψ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
    let V : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo 0 (2 * π) ∧ 0 < p.1 ∧ p.1 < (ψ p.2)⁻¹}
    have hVm : MeasurableSet V :=
      (measurableSet_Ioo.preimage measurable_snd).inter
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst ((hcont.measurable.comp measurable_snd).inv)))
    have hΨ_sub : Ψ '' V ⊆ polar2 Ω := by
      rintro _ ⟨⟨r, θ⟩, ⟨-, hrpos, hrlt⟩, rfl⟩ x hx
      dsimp only [Ψ]
      calc x.1 * (r * Real.cos θ) + x.2 * (r * Real.sin θ)
          = r * (x.1 * Real.cos θ + x.2 * Real.sin θ) := by ring
        _ ≤ r * ψ θ := mul_le_mul_of_nonneg_left (hx θ) hrpos.le
        _ ≤ (ψ θ)⁻¹ * ψ θ := mul_le_mul_of_nonneg_right hrlt.le (hpos θ).le
        _ = 1 := inv_mul_cancel₀ (hpos θ).ne'
    have hΨ_inj : InjOn Ψ V := by
      rintro ⟨r1, θ1⟩ ⟨hθ1, hr1, -⟩ ⟨r2, θ2⟩ ⟨hθ2, hr2, -⟩ heq
      simp only [Ψ, Prod.mk.injEq] at heq
      have hreq : r1 = r2 := by
        have hsq : r1 ^ 2 = r2 ^ 2 := by
          calc r1 ^ 2 = (r1 * Real.cos θ1) ^ 2 + (r1 * Real.sin θ1) ^ 2 := by
                linear_combination -r1 ^ 2 * Real.cos_sq_add_sin_sq θ1
            _ = (r2 * Real.cos θ2) ^ 2 + (r2 * Real.sin θ2) ^ 2 := by rw [heq.1, heq.2]
            _ = r2 ^ 2 := by linear_combination r2 ^ 2 * Real.cos_sq_add_sin_sq θ2
        have hr1' : 0 < r1 := hr1
        have hr2' : 0 < r2 := hr2
        nlinarith
      subst hreq
      refine Prod.ext rfl ?_
      have hc : Real.cos θ1 = Real.cos θ2 := mul_left_cancel₀ hr1.ne' heq.1
      have hs : Real.sin θ1 = Real.sin θ2 := mul_left_cancel₀ hr1.ne' heq.2
      have hcd : Real.cos (θ1 - θ2) = 1 := by
        rw [Real.cos_sub, hc, hs, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq θ2
      by_contra hne
      have habs : 0 < |θ1 - θ2| ∧ |θ1 - θ2| < 2 * π :=
        ⟨abs_pos.mpr (sub_ne_zero.mpr hne),
          abs_lt.mpr ⟨by linarith [hθ1.1, hθ2.2], by linarith [hθ1.2, hθ2.1]⟩⟩
      have hca : Real.cos |θ1 - θ2| = 1 := by rwa [Real.cos_abs]
      have : Real.sin (|θ1 - θ2| / 2) = 0 := by
        have : 1 - 2 * Real.sin (|θ1 - θ2| / 2) ^ 2 = 1 := by
          have h2 := Real.cos_two_mul (|θ1 - θ2| / 2)
          have h3 := Real.sin_sq_add_cos_sq (|θ1 - θ2| / 2)
          rw [show 2 * (|θ1 - θ2| / 2) = |θ1 - θ2| by ring] at h2
          linarith
        nlinarith
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne' this
    let dΨ : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Real.cos p.2, Real.sin p.2) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-p.1 * Real.sin p.2, p.1 * Real.cos p.2)
    have hΨd : ∀ p, HasFDerivAt Ψ (dΨ p) p := fun p => by
      have hf1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.cos q.2)
          (Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (-p.1 * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
          ((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
          (ContinuousLinearMap.ext fun q => by simp; ring)
      have hf2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.sin q.2)
          (Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
          ((Real.hasDerivAt_sin p.2).comp_hasFDerivAt p
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
          (ContinuousLinearMap.ext fun q => by simp; ring)
      exact (hf1.prodMk hf2).congr_fderiv (ContinuousLinearMap.ext fun q => by ext <;> simp [dΨ,
        mul_comm])
    have hdet : ∀ p ∈ V, |(dΨ p).det| = p.1 := by
      intro p hp
      let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
        Module.Basis.ofEquivFun
          { toFun := fun q i => if i = 0 then q.1 else q.2
            invFun := fun f => (f 0, f 1)
            left_inv := fun q => by simp
            right_inv := fun f => by ext i; fin_cases i <;> simp
            map_add' := fun q1 q2 => by ext i; fin_cases i <;> simp
            map_smul' := fun c q => by ext i; fin_cases i <;> simp }
      change |(dΨ p).toLinearMap.det| = _
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have h00 : LinearMap.toMatrix b b (dΨ p).toLinearMap 0 0 = Real.cos p.2 := by
        simp [dΨ, b, LinearMap.toMatrix_apply]
      have h10 : LinearMap.toMatrix b b (dΨ p).toLinearMap 1 0 = Real.sin p.2 := by
        simp [dΨ, b, LinearMap.toMatrix_apply]
      have h01 : LinearMap.toMatrix b b (dΨ p).toLinearMap 0 1 = -p.1 * Real.sin p.2 := by
        simp [dΨ, b, LinearMap.toMatrix_apply]
      have h11 : LinearMap.toMatrix b b (dΨ p).toLinearMap 1 1 = p.1 * Real.cos p.2 := by
        simp [dΨ, b, LinearMap.toMatrix_apply]
      rw [h00, h01, h10, h11]
      have hval : Real.cos p.2 * (p.1 * Real.cos p.2) - (-p.1 * Real.sin p.2) * Real.sin p.2 =
          p.1 := by linear_combination p.1 * Real.cos_sq_add_sin_sq p.2
      rw [hval, abs_of_pos hp.2.1]
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; infer_instance
    have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hVm
      (fun p _ => (hΨd p).hasFDerivWithinAt) hΨ_inj (fun _ => (1 : ℝ≥0∞))
    rw [setLIntegral_one] at hcov
    have hlhs : ∫⁻ p in V, ENNReal.ofReal |(dΨ p).det| * 1 =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..π, (ψ θ)⁻¹ ^ 2) := by
      have hcongr : ∫⁻ p in V, ENNReal.ofReal |(dΨ p).det| * 1 =
          ∫⁻ p, V.indicator (fun q => ENNReal.ofReal q.1) p := by
        rw [lintegral_indicator hVm]
        exact setLIntegral_congr_fun hVm fun p hp => by rw [mul_one, hdet p hp]
      rw [hcongr, Measure.volume_eq_prod, lintegral_prod_symm _
        (measurable_fst.ennreal_ofReal.indicator hVm).aemeasurable]
      have hinner : ∀ θ : ℝ, ∫⁻ r, V.indicator (fun q => ENNReal.ofReal q.1) (r, θ) =
          (Ioo (0 : ℝ) (2 * π)).indicator
            (fun s => ENNReal.ofReal ((ψ s)⁻¹ ^ 2 / 2)) θ := by
        intro θ
        by_cases hθ : θ ∈ Ioo (0 : ℝ) (2 * π)
        · rw [indicator_of_mem hθ]
          have hind : (fun r : ℝ => V.indicator (fun q => ENNReal.ofReal q.1) (r, θ)) =
              (Ioo (0 : ℝ) (ψ θ)⁻¹).indicator (fun r => ENNReal.ofReal r) := by
            ext r; by_cases hr : r ∈ Ioo (0 : ℝ) (ψ θ)⁻¹
            · have hm : (r, θ) ∈ V := ⟨hθ, hr.1, hr.2⟩
              rw [indicator_of_mem hr, indicator_of_mem hm]
            · have hnm : (r, θ) ∉ V := fun h => hr ⟨h.2.1, h.2.2⟩
              rw [indicator_of_notMem hr, indicator_of_notMem hnm]
          have hi : IntegrableOn (fun r : ℝ => r) (Ioc 0 (ψ θ)⁻¹) :=
            (continuous_id' : Continuous fun r : ℝ =>
              r).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
          have hval := ofReal_integral_eq_lintegral_ofReal hi
            (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hr.1.le)
          simp only [hind, lintegral_indicator measurableSet_Ioo]
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← hval,
            ← intervalIntegral.integral_of_le (inv_nonneg.mpr (hpos θ).le)]
          simp
        · rw [indicator_of_notMem hθ]
          have : (fun r : ℝ => V.indicator (fun q => ENNReal.ofReal q.1) (r, θ)) = fun _ => 0 := by
            ext r; have hnm : (r, θ) ∉ V :=
              fun h => hθ h.1; exact indicator_of_notMem hnm (fun q : ℝ × ℝ => ENNReal.ofReal q.1)
          simp [this]
      simp_rw [hinner]
      have hgc : Continuous (fun s : ℝ => (ψ s)⁻¹ ^ 2) :=
        (hcont.inv₀ fun s => (hpos s).ne').pow 2
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal (hgc.div_const 2).integrableOn_Ioc
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ => by positivity),
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      congr 1
      rw [intervalIntegral.integral_div,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hgc.intervalIntegrable 0 π) (hgc.intervalIntegrable π (2 * π))]
      have hsh := intervalIntegral.integral_comp_add_right (fun s => (ψ s)⁻¹ ^ 2) π (a := 0) (b :=
        π)
      rw [zero_add, ← two_mul] at hsh
      have heq2 : (∫ s in π..(2 * π), (ψ s)⁻¹ ^ 2) = ∫ s in (0 : ℝ)..π, (ψ s)⁻¹ ^ 2 := by
        rw [← hsh]; exact intervalIntegral.integral_congr fun s _ => by simp [hper]
      rw [heq2]; ring
    rw [← hlhs, ← hcov]
    exact measure_mono hΨ_sub
  -- Combine with `blaschke_santalo_2d` and Cauchy-Schwarz.
  let I1 : ℝ := ∫ θ in (0 : ℝ)..π, ψ θ * (ψ θ + ψ'' θ)
  let I2 : ℝ := ∫ θ in (0 : ℝ)..π, (ψ θ)⁻¹ ^ 2
  clear hsupport; have hI1_0 : 0 ≤ I1 := intervalIntegral.integral_nonneg Real.pi_pos.le
    fun θ _ => mul_nonneg (hpos θ).le (hcurv θ).le
  have hI2_0 : 0 ≤ I2 := intervalIntegral.integral_nonneg Real.pi_pos.le
    fun θ _ => sq_nonneg _
  have hI12 : I1 * I2 ≤ π ^ 2 := by
    have hen : ENNReal.ofReal (I1 * I2) ≤ ENNReal.ofReal (π ^ 2) := by
      rw [ENNReal.ofReal_mul hI1_0]
      exact (mul_le_mul hvolΩ hvolP bot_le bot_le).trans
        (blaschke_santalo_2d hΩconv hΩc hΩsym hr0 hΩball)
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg π)).mp hen
  -- Elementary Cauchy-Schwarz: `(∫ F G)² ≤ (∫ F²)(∫ G²)`.
  let F : ℝ → ℝ := fun u => √(ψ u * (ψ u + ψ'' u))
  let G : ℝ → ℝ := fun u => (ψ u)⁻¹
  let J : ℝ := ∫ u in (0 : ℝ)..π, F u * G u
  have hFG : ∀ u, F u * G u = √(1 + ψ'' u / ψ u) := fun u => by
    have hp := hpos u
    simp only [F, G]
    rw [← Real.sqrt_sq (inv_nonneg.mpr hp.le), ← Real.sqrt_mul (mul_nonneg hp.le (hcurv u).le)]
    congr 1; field_simp
  have hcs : J ^ 2 ≤ I1 * I2 := by
    clear hcont1 hper1 hψ_shift; have hI2_pos : 0 < I2 := intervalIntegral.integral_pos Real.pi_pos
      ((hcont.inv₀ fun u => (hpos u).ne').pow 2).continuousOn
      (fun u _ => sq_nonneg _) ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, pow_pos (inv_pos.mpr (hpos 0)) 2⟩
    have hFc : Continuous F := by fun_prop
    have hGc : Continuous G := hcont.inv₀ fun u => (hpos u).ne'
    have hq : 0 ≤ ∫ u in (0 : ℝ)..π, (I2 * F u - J * G u) ^ 2 :=
      intervalIntegral.integral_nonneg Real.pi_pos.le fun u _ => sq_nonneg _
    have hexp : (∫ u in (0 : ℝ)..π, (I2 * F u - J * G u) ^ 2) =
        I2 ^ 2 * I1 - 2 * I2 * J ^ 2 + J ^ 2 * I2 := by
      have hF2 : ∀ u, F u ^ 2 = ψ u * (ψ u + ψ'' u) := fun u =>
        Real.sq_sqrt (mul_nonneg (hpos u).le (hcurv u).le)
      have h1 : (fun u => (I2 * F u - J * G u) ^ 2) =
          fun u => I2 ^ 2 * (ψ u * (ψ u + ψ'' u)) + (-(2 * I2 * J) * (F u * G u) +
            J ^ 2 * G u ^ 2) := by
        ext u; rw [← hF2 u]; ring
      rw [h1, intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      change I2 ^ 2 * I1 + (-(2 * I2 * J) * J + J ^ 2 * I2) = _
      ring
    rw [hexp] at hq
    nlinarith
  clear hsupport_strict hcont; have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg Real.pi_pos.le
    fun u _ => by rw [hFG]; exact Real.sqrt_nonneg _
  have hJ_le : J ≤ π := le_of_sq_le_sq (hcs.trans hI12) Real.pi_nonneg
  simpa only [J, hFG] using hJ_le

/-! ### Part II: Schmidt's 2D hyperbolic isodiametric inequality -/

/-- Hyperbolic area `∫⁻_E y⁻² dx dy` in the upper half-plane `ℍ² = {(x, y) ∈ ℝ² : y > 0}`. -/
noncomputable def hypArea (E : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  ∫⁻ p in E, ENNReal.ofReal ((p.2 ^ 2)⁻¹)

/-- Squared chordal hyperbolic distance `4 sinh²(d_ℍ(p, q) / 2)` on `ℍ²`. -/
noncomputable def hypDistSq (p q : ℝ × ℝ) : ℝ :=
  ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) / (p.2 * q.2)

/-- Closed hyperbolic disk `{p ∈ ℍ² : cosh d_ℍ(p, i) ≤ √(1 + S²)}` of radius `arcsinh S`
around `i = (0, 1)`. -/
noncomputable def hypDisk (S : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ hypDistSq p (0, 1) ≤ 2 * (√(1 + S ^ 2) - 1)}

/-- Polar evaluation `∫⁻_{u²+v² ≤ ρ²} 4 / (1 - u² - v²)² = 2 π ρ² / (1 - ρ²)` for `0 < ρ < 1`. -/
private lemma radial_poincare_lintegral {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1) :
    ∫⁻ w in {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ ρ ^ 2},
      ENNReal.ofReal (4 / (1 - w.1 ^ 2 - w.2 ^ 2) ^ 2) =
      ENNReal.ofReal (2 * π * (2 * ρ ^ 2 / (1 - ρ ^ 2))) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let U : Set (ℝ × ℝ) := {w | w.1 ^ 2 + w.2 ^ 2 ≤ ρ ^ 2}
  let pol : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
  let P : Set (ℝ × ℝ) := Ioc 0 ρ ×ˢ Ioo 0 (2 * π)
  have hPm : MeasurableSet P := measurableSet_Ioc.prod measurableSet_Ioo
  have hpol_inj : InjOn pol P := by
    rintro ⟨r1, θ1⟩ ⟨hr1, hθ1⟩ ⟨r2, θ2⟩ ⟨hr2, hθ2⟩ heq
    simp only [pol, Prod.mk.injEq] at heq
    have hreq : r1 = r2 := by
      have hsq : r1 ^ 2 = r2 ^ 2 := by
        calc r1 ^ 2 = (r1 * Real.cos θ1) ^ 2 + (r1 * Real.sin θ1) ^ 2 := by
              linear_combination -r1 ^ 2 * Real.cos_sq_add_sin_sq θ1
          _ = (r2 * Real.cos θ2) ^ 2 + (r2 * Real.sin θ2) ^ 2 := by rw [heq.1, heq.2]
          _ = r2 ^ 2 := by linear_combination r2 ^ 2 * Real.cos_sq_add_sin_sq θ2
      nlinarith [hr1.1, hr2.1]
    subst hreq; refine Prod.ext rfl ?_
    have hc : Real.cos θ1 = Real.cos θ2 := mul_left_cancel₀ hr1.1.ne' heq.1
    have hs : Real.sin θ1 = Real.sin θ2 := mul_left_cancel₀ hr1.1.ne' heq.2
    have hcd : Real.cos |θ1 - θ2| = 1 := by
      rw [Real.cos_abs, Real.cos_sub, hc, hs, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq θ2
    by_contra hne
    have h0 : 0 < |θ1 - θ2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have h2 : |θ1 - θ2| < 2 * π :=
      abs_lt.mpr ⟨by linarith [hθ1.1, hθ2.2], by linarith [hθ1.2, hθ2.1]⟩
    have hs0 : Real.sin (|θ1 - θ2| / 2) ^ 2 = 0 := by
      have ha := Real.cos_two_mul (|θ1 - θ2| / 2)
      have hb := Real.sin_sq_add_cos_sq (|θ1 - θ2| / 2)
      rw [show 2 * (|θ1 - θ2| / 2) = |θ1 - θ2| by ring] at ha; linarith
    exact (pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) 2).ne' hs0
  have hU_diff : volume (U \ pol '' P) = 0 := by
    have hsub : U \ pol '' P ⊆ univ ×ˢ ({0} : Set ℝ) := by
      rintro ⟨u, v⟩ ⟨huv, hn⟩
      refine ⟨trivial, ?_⟩
      change u ^ 2 + v ^ 2 ≤ ρ ^ 2 at huv
      by_contra hv0; apply hn
      have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv0
      have huv_pos : 0 < u ^ 2 + v ^ 2 := by linarith [sq_nonneg u]
      let r : ℝ := √(u ^ 2 + v ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr huv_pos
      have hr2 : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt huv_pos.le
      have hr_le : r ≤ ρ := by rw [← Real.sqrt_sq hρ_pos.le]; exact Real.sqrt_le_sqrt huv
      have hur_lo : -1 ≤ u / r := (le_div_iff₀ hr_pos).mpr (by nlinarith [sq_nonneg (u + r)])
      have hur_hi : u / r ≤ 1 := (div_le_one hr_pos).mpr (by nlinarith [sq_nonneg (u - r)])
      let α : ℝ := Real.arccos (u / r)
      have hα_pos : 0 < α := lt_of_le_of_ne (Real.arccos_nonneg _) fun h => by
        have h1 : u / r = 1 := by
          have := congr_arg Real.cos h.symm
          rwa [Real.cos_arccos hur_lo hur_hi, Real.cos_zero] at this
        have hu : u = r := by have := (div_eq_iff hr_pos.ne').mp h1; linarith
        nlinarith
      have hα_lt : α < π := lt_of_le_of_ne (Real.arccos_le_pi _) fun h => by
        have h1 : u / r = -1 := by
          have := congr_arg Real.cos h
          rwa [Real.cos_arccos hur_lo hur_hi, Real.cos_pi] at this
        have hu : u = -r := by have := (div_eq_iff hr_pos.ne').mp h1; linarith
        nlinarith
      have hcosα : r * Real.cos α = u := by
        dsimp [α]; rw [Real.cos_arccos hur_lo hur_hi]; exact mul_div_cancel₀ u hr_pos.ne'
      have hsinα : (r * Real.sin α) ^ 2 = v ^ 2 := by
        calc (r * Real.sin α) ^ 2 = r ^ 2 * (1 - Real.cos α ^ 2) := by
              linear_combination r ^ 2 * Real.cos_sq_add_sin_sq α
          _ = r ^ 2 - (r * Real.cos α) ^ 2 := by ring
          _ = v ^ 2 := by rw [hr2, hcosα]; ring
      have hsp : 0 ≤ r * Real.sin α :=
        mul_nonneg hr_pos.le (Real.sin_nonneg_of_mem_Icc ⟨hα_pos.le, hα_lt.le⟩)
      rcases lt_or_gt_of_ne hv0 with hvn | hvp
      · have hsv : r * Real.sin α = -v := by nlinarith [hsp]
        refine ⟨(r, 2 * π - α), ⟨⟨hr_pos, hr_le⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        ext <;> dsimp only [pol]
        · rw [Real.cos_two_pi_sub]; exact hcosα
        · rw [Real.sin_two_pi_sub, mul_neg, hsv, neg_neg]
      · have hsv : r * Real.sin α = v := by nlinarith [hsp]
        exact ⟨(r, α), ⟨⟨hr_pos, hr_le⟩, ⟨hα_pos, by linarith [Real.pi_pos]⟩⟩, Prod.ext hcosα hsv⟩
    refine measure_mono_null hsub ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  have hpol_sub : pol '' P ⊆ U := by
    rintro _ ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
    change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 ≤ ρ ^ 2
    have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [this]; nlinarith [hr.1, hr.2]
  have hae : (pol '' P : Set (ℝ × ℝ)) =ᵐ[volume] U :=
    (ae_le_set.mpr (by simp [Set.sdiff_eq_empty.mpr hpol_sub])).antisymm (ae_le_set.mpr hU_diff)
  change ∫⁻ w in U, _ = _
  rw [← Measure.restrict_congr_set hae]
  let dpol : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Real.cos p.2, Real.sin p.2) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-p.1 * Real.sin p.2, p.1 * Real.cos p.2)
  have hpold : ∀ p, HasFDerivAt pol (dpol p) p := fun p => by
    have hf1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.cos q.2)
        (Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-p.1 * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
        ((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun q => by simp; ring)
    have hf2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.sin q.2)
        (Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
        ((Real.hasDerivAt_sin p.2).comp_hasFDerivAt p
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun q => by simp; ring)
    exact (hf1.prodMk hf2).congr_fderiv
      (ContinuousLinearMap.ext fun q => by ext <;> simp [dpol, mul_comm])
  have hdet_pol : ∀ p ∈ P, |(dpol p).det| = p.1 := fun p hp => by
    let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
      Module.Basis.ofEquivFun
        { toFun := fun q i => if i = 0 then q.1 else q.2
          invFun := fun f => (f 0, f 1)
          left_inv := fun q => by simp
          right_inv := fun f => by ext i; fin_cases i <;> simp
          map_add' := fun q1 q2 => by ext i; fin_cases i <;> simp
          map_smul' := fun c q => by ext i; fin_cases i <;> simp }
    change |(dpol p).toLinearMap.det| = p.1
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix b b (dpol p).toLinearMap 0 0 = Real.cos p.2 := by
      simp [dpol, b, LinearMap.toMatrix_apply]
    have h10 : LinearMap.toMatrix b b (dpol p).toLinearMap 1 0 = Real.sin p.2 := by
      simp [dpol, b, LinearMap.toMatrix_apply]
    have h01 : LinearMap.toMatrix b b (dpol p).toLinearMap 0 1 = -p.1 * Real.sin p.2 := by
      simp [dpol, b, LinearMap.toMatrix_apply]
    have h11 : LinearMap.toMatrix b b (dpol p).toLinearMap 1 1 = p.1 * Real.cos p.2 := by
      simp [dpol, b, LinearMap.toMatrix_apply]
    rw [h00, h01, h10, h11,
      show Real.cos p.2 * (p.1 * Real.cos p.2) - (-p.1 * Real.sin p.2) * Real.sin p.2 = p.1 by
        linear_combination p.1 * Real.cos_sq_add_sin_sq p.2,
      abs_of_pos hp.1.1]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hPm
    (fun p _ => (hpold p).hasFDerivWithinAt) hpol_inj]
  have hrad : ∫⁻ p in P, ENNReal.ofReal |(dpol p).det| *
      ENNReal.ofReal (4 / (1 - (pol p).1 ^ 2 - (pol p).2 ^ 2) ^ 2) =
      ∫⁻ p in P, ENNReal.ofReal (4 * p.1 / (1 - p.1 ^ 2) ^ 2) * 1 := by
    refine setLIntegral_congr_fun hPm fun p hp => ?_
    rw [mul_one, hdet_pol p hp, ← ENNReal.ofReal_mul hp.1.1.le]
    congr 1
    have : 1 - (pol p).1 ^ 2 - (pol p).2 ^ 2 = 1 - p.1 ^ 2 := by
      dsimp [pol]; linear_combination -p.1 ^ 2 * Real.cos_sq_add_sin_sq p.2
    rw [this]; ring
  clear hpold hPm hdet_pol; rw [hrad, Measure.volume_eq_prod]; dsimp only [P]
  rw [← Measure.prod_restrict, lintegral_prod_mul
    (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (4 * r / (1 - r ^ 2) ^ 2)).aemeasurable
    aemeasurable_const]
  have hθ_int : ∫⁻ _ in Ioo (0 : ℝ) (2 * π), (1 : ℝ≥0∞) = ENNReal.ofReal (2 * π) := by
    rw [setLIntegral_one, Real.volume_Ioo, sub_zero]
  have hr_int : ∫⁻ r in Ioc (0 : ℝ) ρ, ENNReal.ofReal (4 * r / (1 - r ^ 2) ^ 2) =
      ENNReal.ofReal (2 * ρ ^ 2 / (1 - ρ ^ 2)) := by
    have hcont_r : ContinuousOn (fun r : ℝ => 4 * r / (1 - r ^ 2) ^ 2) (Icc 0 ρ) :=
      (by fun_prop : Continuous fun r : ℝ => 4 * r).continuousOn.div
        ((by fun_prop : Continuous fun r : ℝ => (1 - r ^ 2) ^ 2).continuousOn)
        fun r hr => pow_ne_zero 2 (by nlinarith [hr.1, hr.2])
    rw [← ofReal_integral_eq_lintegral_ofReal
        (hcont_r.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
          div_nonneg (mul_nonneg (by norm_num) hr.1.le) (sq_nonneg _)),
      ← intervalIntegral.integral_of_le hρ_pos.le]
    congr 1
    let F : ℝ → ℝ := fun r => 2 / (1 - r ^ 2)
    have hFd : ∀ r ∈ uIcc 0 ρ, HasDerivAt F (4 * r / (1 - r ^ 2) ^ 2) r := by
      intro r hr; rw [uIcc_of_le hρ_pos.le] at hr
      have hne : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
      have hd : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * r) r :=
        ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).pow 2)).congr_deriv (by simp)
      exact ((hasDerivAt_const r (2 : ℝ)).div hd hne).congr_deriv (by field_simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
      (hcont_r.intervalIntegrable_of_Icc hρ_pos.le)]
    dsimp only [F]; have : 1 - ρ ^ 2 ≠ 0 := by nlinarith [hρ_pos]
    field_simp; ring
  have hnn : 0 ≤ 2 * ρ ^ 2 / (1 - ρ ^ 2) := div_nonneg (by positivity) (by nlinarith)
  rw [hr_int, hθ_int, ← ENNReal.ofReal_mul hnn, mul_comm (2 * ρ ^ 2 / (1 - ρ ^ 2))]

/-- Exact hyperbolic area of `hypDisk S`: `2 π (√(1 + S²) - 1)`. -/
theorem hypArea_disk {S : ℝ} (hS : 0 ≤ S) :
    hypArea (hypDisk S) = ENNReal.ofReal (2 * π * (√(1 + S ^ 2) - 1)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let C : ℝ := √(1 + S ^ 2)
  have hC1 : 1 ≤ C := by
    dsimp [C]; exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  by_cases hS0 : S = 0
  · rw [hS0]
    have hsub : hypDisk 0 = {(0, 1)} := by
      ext ⟨x, y⟩; change (0 < y ∧ ((x - 0) ^ 2 + (y - 1) ^ 2) / (y * 1) ≤ _) ↔ _
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.sqrt_one, sub_self, mul_zero, mul_one, mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hy, hle⟩
        have hnum : (x - 0) ^ 2 + (y - 1) ^ 2 ≤ 0 := by
          have := (div_le_iff₀ hy).mp hle; linarith
        exact ⟨by nlinarith [sq_nonneg x, sq_nonneg (y - 1)],
          by nlinarith [sq_nonneg x, sq_nonneg (y - 1)]⟩
      · rintro ⟨hx, hy⟩; simp [hx, hy]
    rw [hsub, hypArea]
    have hsing : volume ({((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)) = 0 := by
      have : ({((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)) = ({0} : Set ℝ) ×ˢ ({1} : Set ℝ) := by
        ext ⟨x, y⟩; simp
      rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp
    simp [Measure.restrict_eq_zero.mpr hsing]
  have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
  have hCgt : 1 < C := by
    dsimp [C]
    calc (1 : ℝ) = √1 := by simp
      _ < √(1 + S ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by linarith [sq_pos_of_pos hSpos])
  let ρ : ℝ := √((C - 1) / (C + 1))
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hρ_sq : ρ ^ 2 = (C - 1) / (C + 1) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hρ_lt1 : ρ < 1 := by
    have : ρ ^ 2 < 1 ^ 2 := by rw [hρ_sq, one_pow, div_lt_one (by linarith)]; linarith
    nlinarith [hρ_pos]
  -- Polar-Cayley chart `(r, θ) ↦ Cayley(r cos θ, r sin θ)` on `(0, ρ] × (0, 2π)`.
  let cay : ℝ × ℝ → ℝ × ℝ := fun w =>
    (2 * w.2 / ((1 - w.1) ^ 2 + w.2 ^ 2), (1 - w.1 ^ 2 - w.2 ^ 2) / ((1 - w.1) ^ 2 + w.2 ^ 2))
  let U : Set (ℝ × ℝ) := {w | w.1 ^ 2 + w.2 ^ 2 ≤ ρ ^ 2}
  have hUm : MeasurableSet U := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hden_pos : ∀ w ∈ U, 0 < (1 - w.1) ^ 2 + w.2 ^ 2 := by
    intro w hw; change w.1 ^ 2 + w.2 ^ 2 ≤ ρ ^ 2 at hw
    have : w.1 < 1 := by nlinarith [sq_nonneg w.2, sq_nonneg (w.1 - 1)]
    positivity
  have hcay_img : cay '' U = hypDisk S := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨u, v⟩, huv, heq⟩
      rw [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      change u ^ 2 + v ^ 2 ≤ ρ ^ 2 at huv
      have hd : 0 < (1 - u) ^ 2 + v ^ 2 := hden_pos (u, v) huv
      have h1mr : 0 < 1 - u ^ 2 - v ^ 2 := by nlinarith
      refine ⟨div_pos h1mr hd, ?_⟩
      change ((2 * v / ((1 - u) ^ 2 + v ^ 2) - 0) ^ 2 +
        ((1 - u ^ 2 - v ^ 2) / ((1 - u) ^ 2 + v ^ 2) - 1) ^ 2) /
        ((1 - u ^ 2 - v ^ 2) / ((1 - u) ^ 2 + v ^ 2) * 1) ≤ 2 * (C - 1)
      have hid : ((2 * v / ((1 - u) ^ 2 + v ^ 2) - 0) ^ 2 +
          ((1 - u ^ 2 - v ^ 2) / ((1 - u) ^ 2 + v ^ 2) - 1) ^ 2) /
          ((1 - u ^ 2 - v ^ 2) / ((1 - u) ^ 2 + v ^ 2) * 1) =
          4 * (u ^ 2 + v ^ 2) / (1 - (u ^ 2 + v ^ 2)) := by
        have hd' : (1 - u) ^ 2 + v ^ 2 ≠ 0 := hd.ne'
        have h1' : 1 - u ^ 2 - v ^ 2 ≠ 0 := h1mr.ne'
        have h1'' : 1 - (u ^ 2 + v ^ 2) ≠ 0 := by linarith
        field_simp; ring
      rw [hid, div_le_iff₀ (by linarith)]
      have : (C + 1) * (u ^ 2 + v ^ 2) ≤ C - 1 := by
        have := (le_div_iff₀ (by linarith : 0 < C + 1)).mp (huv.trans_eq hρ_sq); linarith
      nlinarith
    · rintro ⟨hy, hle⟩
      change ((x - 0) ^ 2 + (y - 1) ^ 2) / (y * 1) ≤ 2 * (C - 1) at hle
      have hD : 0 < x ^ 2 + (y + 1) ^ 2 := by positivity
      let u : ℝ := (x ^ 2 + y ^ 2 - 1) / (x ^ 2 + (y + 1) ^ 2)
      let v : ℝ := 2 * x / (x ^ 2 + (y + 1) ^ 2)
      have hr2 : u ^ 2 + v ^ 2 = (x ^ 2 + (y - 1) ^ 2) / (x ^ 2 + (y + 1) ^ 2) := by
        dsimp [u, v]; field_simp; ring
      refine ⟨(u, v), ?_, ?_⟩
      · change u ^ 2 + v ^ 2 ≤ ρ ^ 2
        rw [hr2, hρ_sq, div_le_div_iff₀ hD (by linarith)]
        have hle' := (div_le_iff₀ (by linarith : 0 < y * 1)).mp hle
        nlinarith
      · have h1mu : (1 - u) ^ 2 + v ^ 2 = 4 / (x ^ 2 + (y + 1) ^ 2) := by
          dsimp [u, v]; field_simp; ring
        have h1mr : 1 - u ^ 2 - v ^ 2 = 4 * y / (x ^ 2 + (y + 1) ^ 2) := by
          dsimp [u, v]; field_simp; ring
        ext <;> dsimp [cay]
        · rw [h1mu]; dsimp [v]; field_simp; ring
        · rw [h1mu, h1mr]; have : y ≠ 0 := hy.ne'; field_simp
  have hcay_inj : InjOn cay U := by
    rintro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
    have inv : ∀ u v : ℝ, (u, v) ∈ U →
        let p := cay (u, v)
        ((p.1 ^ 2 + p.2 ^ 2 - 1) / (p.1 ^ 2 + (p.2 + 1) ^ 2),
         2 * p.1 / (p.1 ^ 2 + (p.2 + 1) ^ 2)) = (u, v) := by
      intro u v huv
      have hd : ((1 - u) ^ 2 + v ^ 2) ≠ 0 := (hden_pos (u, v) huv).ne'
      dsimp only [cay]
      have hsum : (2 * v / ((1 - u) ^ 2 + v ^ 2)) ^ 2 +
          ((1 - u ^ 2 - v ^ 2) / ((1 - u) ^ 2 + v ^ 2) + 1) ^ 2 =
          4 / ((1 - u) ^ 2 + v ^ 2) := by field_simp; ring
      ext <;> dsimp <;> rw [hsum] <;> field_simp <;> ring
    have e1 := inv u1 v1 h1
    have e2 := inv u2 v2 h2
    dsimp only at e1 e2
    rw [heq] at e1
    exact e1.symm.trans e2
  let dcay : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun w =>
    let D := (1 - w.1) ^ 2 + w.2 ^ 2
    let a := 4 * (1 - w.1) * w.2 / D ^ 2
    let b := 2 * ((1 - w.1) ^ 2 - w.2 ^ 2) / D ^ 2
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a, b) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (b, -a)
  have hcayd : ∀ w ∈ U, HasFDerivAt cay (dcay w) w := by
    intro w hw
    have hD : (1 - w.1) ^ 2 + w.2 ^ 2 ≠ 0 := (hden_pos w hw).ne'
    have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hDd : HasFDerivAt (fun q : ℝ × ℝ => (1 - q.1) ^ 2 + q.2 ^ 2)
        ((-2 * (1 - w.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (2 * w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => (1 - q.1) ^ 2)
          ((-2 * (1 - w.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
        (((hasFDerivAt_const (1 : ℝ) w).sub hfst).pow 2).congr_fderiv
          (ContinuousLinearMap.ext fun q => by simp)
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ 2)
          ((2 * w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
        (hsnd.pow 2).congr_fderiv (ContinuousLinearMap.ext fun q => by simp)
      exact h1.add h2
    have hn1 : HasFDerivAt (fun q : ℝ × ℝ => 2 * q.2)
        ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := hsnd.const_mul 2
    have hn2 : HasFDerivAt (fun q : ℝ × ℝ => 1 - q.1 ^ 2 - q.2 ^ 2)
        ((-2 * w.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-2 * w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
      (((hasFDerivAt_const (1 : ℝ) w).sub (hfst.pow 2)).sub (hsnd.pow 2)).congr_fderiv
        (ContinuousLinearMap.ext fun q => by simp; ring)
    have hDinv : HasFDerivAt (fun q : ℝ × ℝ => ((1 - q.1) ^ 2 + q.2 ^ 2)⁻¹)
        (-(((1 - w.1) ^ 2 + w.2 ^ 2) ^ 2)⁻¹ • ((-2 * (1 - w.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) w :=
      (hasDerivAt_inv hD).comp_hasFDerivAt w hDd |>.congr_fderiv
        (ContinuousLinearMap.ext fun q => by simp)
    have hq1 : HasFDerivAt (fun q : ℝ × ℝ => 2 * q.2 * ((1 - q.1) ^ 2 + q.2 ^ 2)⁻¹) _ w :=
      hn1.mul hDinv
    have hq2 : HasFDerivAt (fun q : ℝ × ℝ =>
      (1 - q.1 ^ 2 - q.2 ^ 2) * ((1 - q.1) ^ 2 + q.2 ^ 2)⁻¹) _ w := hn2.mul hDinv
    simp_rw [show cay = fun q : ℝ × ℝ => (2 * q.2 * ((1 - q.1) ^ 2 + q.2 ^ 2)⁻¹,
      (1 - q.1 ^ 2 - q.2 ^ 2) * ((1 - q.1) ^ 2 + q.2 ^ 2)⁻¹) by ext q <;> simp [cay,
        div_eq_mul_inv]]
    exact (hq1.prodMk hq2).congr_fderiv
      (ContinuousLinearMap.ext fun q => by ext <;> simp [dcay] <;> field_simp <;> ring)
  have hdet_cay : ∀ w ∈ U, |(dcay w).det| * (((cay w).2 ^ 2)⁻¹) =
      4 / (1 - w.1 ^ 2 - w.2 ^ 2) ^ 2 := by
    intro w hw
    have hD : 0 < (1 - w.1) ^ 2 + w.2 ^ 2 := hden_pos w hw
    change w.1 ^ 2 + w.2 ^ 2 ≤ ρ ^ 2 at hw
    have h1mr : 0 < 1 - w.1 ^ 2 - w.2 ^ 2 := by nlinarith
    let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
      Module.Basis.ofEquivFun
        { toFun := fun q i => if i = 0 then q.1 else q.2
          invFun := fun f => (f 0, f 1)
          left_inv := fun q => by simp
          right_inv := fun f => by ext i; fin_cases i <;> simp
          map_add' := fun q1 q2 => by ext i; fin_cases i <;> simp
          map_smul' := fun c q => by ext i; fin_cases i <;> simp }
    have hdet : |(dcay w).det| = 4 / ((1 - w.1) ^ 2 + w.2 ^ 2) ^ 2 := by
      change |(dcay w).toLinearMap.det| = _
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have m00 : LinearMap.toMatrix b b (dcay w).toLinearMap 0 0 =
          4 * (1 - w.1) * w.2 / ((1 - w.1) ^ 2 + w.2 ^ 2) ^ 2 := by
            simp [dcay, b, LinearMap.toMatrix_apply]
      have m10 : LinearMap.toMatrix b b (dcay w).toLinearMap 1 0 =
          2 * ((1 - w.1) ^ 2 - w.2 ^ 2) / ((1 - w.1) ^ 2 + w.2 ^ 2) ^ 2 := by
            simp [dcay, b, LinearMap.toMatrix_apply]
      have m01 : LinearMap.toMatrix b b (dcay w).toLinearMap 0 1 =
          2 * ((1 - w.1) ^ 2 - w.2 ^ 2) / ((1 - w.1) ^ 2 + w.2 ^ 2) ^ 2 := by
            simp [dcay, b, LinearMap.toMatrix_apply]
      have m11 : LinearMap.toMatrix b b (dcay w).toLinearMap 1 1 =
          -(4 * (1 - w.1) * w.2 / ((1 - w.1) ^ 2 + w.2 ^ 2) ^ 2) := by
            simp [dcay, b, LinearMap.toMatrix_apply]
      rw [m00, m01, m10, m11]
      have hval : (4 * (1 - w.1) * w.2 / ((1 - w.1) ^ 2 + w.2 ^ 2) ^ 2) *
          -(4 * (1 - w.1) * w.2 / ((1 - w.1) ^ 2 + w.2 ^ 2) ^ 2) -
          (2 * ((1 - w.1) ^ 2 - w.2 ^ 2) / ((1 - w.1) ^ 2 + w.2 ^ 2) ^ 2) *
          (2 * ((1 - w.1) ^ 2 - w.2 ^ 2) / ((1 - w.1) ^ 2 + w.2 ^ 2) ^ 2) =
          -(4 / ((1 - w.1) ^ 2 + w.2 ^ 2) ^ 2) := by field_simp; ring
      rw [hval, abs_neg, abs_of_pos (by positivity)]
    rw [hdet]; dsimp only [cay]; field_simp
  rw [hypArea, ← hcay_img,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hUm
      (fun w hw => (hcayd w hw).hasFDerivWithinAt) hcay_inj]
  have h1 : ∫⁻ w in U, ENNReal.ofReal |(dcay w).det| * ENNReal.ofReal (((cay w).2 ^ 2)⁻¹) =
      ∫⁻ w in U, ENNReal.ofReal (4 / (1 - w.1 ^ 2 - w.2 ^ 2) ^ 2) := by
    refine setLIntegral_congr_fun hUm fun w hw => ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _), hdet_cay w hw]
  clear hden_pos hcayd hUm hdet_cay; rw [h1]
  rw [radial_poincare_lintegral hρ_pos hρ_lt1, hρ_sq]
  congr 2
  have : C + 1 ≠ 0 := by linarith
  field_simp; ring

/-- Horocyclic Steiner symmetrization in the upper half-plane along horizontal lines `y = const`. -/
private noncomputable def horoSteiner (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | (∃ x, (x, p.2) ∈ K) ∧ |p.1| ≤ (volume {x : ℝ | (x, p.2) ∈ K}).toReal / 2}

private lemma horoSteiner_props {K : Set (ℝ × ℝ)} {S B : ℝ}
    (hKc : IsCompact K) (_hS : 0 ≤ S) (hB : 0 ≤ B)
    (hsub : K ⊆ hypDisk B)
    (hdiam : ∀ p ∈ K, ∀ q ∈ K, hypDistSq p q ≤ 4 * S ^ 2) :
    IsCompact (horoSteiner K) ∧
      horoSteiner K ⊆ hypDisk B ∧
      (∀ p ∈ horoSteiner K, ∀ q ∈ horoSteiner K, hypDistSq p q ≤ 4 * S ^ 2) ∧
      hypArea (horoSteiner K) = hypArea K ∧
      (∫ p in horoSteiner K, p.1 ^ 2 / p.2 ^ 3 ≤ ∫ p in K, p.1 ^ 2 / p.2 ^ 3) ∧
      (∫ p in horoSteiner K, p.1 ^ 2 / p.2 ^ 3 = ∫ p in K, p.1 ^ 2 / p.2 ^ 3 →
        hypArea (K \ (fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' K) = 0) := by
  let CB : ℝ := √(1 + B ^ 2)
  have hCB1 : 1 ≤ CB := by
    dsimp [CB]; exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  -- `hypDisk B` has uniform bounds `y ∈ [y0, y1]` (`0 < y0`) and `|x| ≤ Xmax`.
  have hdisk_bounds : ∀ p ∈ hypDisk B,
      (CB + B)⁻¹ ≤ p.2 ∧ p.2 ≤ CB + B ∧ |p.1| ≤ CB + B := by
    rintro ⟨x, y⟩ ⟨hy, hle⟩
    change ((x - 0) ^ 2 + (y - 1) ^ 2) / (y * 1) ≤ 2 * (CB - 1) at hle
    have hle' : x ^ 2 + y ^ 2 + 1 ≤ 2 * CB * y := by
      have := (div_le_iff₀ (by linarith : 0 < y * 1)).mp hle; linarith
    have hCB_sq : CB ^ 2 = 1 + B ^ 2 := Real.sq_sqrt (by positivity)
    have hpos : 0 < CB + B := by linarith
    have hy_hi : y ≤ CB + B := by nlinarith [sq_nonneg x, sq_nonneg (y - CB)]
    have hy_lo : (CB + B)⁻¹ ≤ y := by
      rw [inv_le_iff_one_le_mul₀' hpos]
      have : (y - (CB - B)) * (y - (CB + B)) ≤ 0 := by nlinarith [sq_nonneg x]
      have hge : CB - B ≤ y := by
        by_contra hlt; have : 0 < (y - (CB - B)) * (y - (CB + B)) :=
          mul_pos_of_neg_of_neg (by linarith) (by linarith)
        linarith
      calc (1 : ℝ) = (CB + B) * (CB - B) := by nlinarith
        _ ≤ (CB + B) * y := mul_le_mul_of_nonneg_left hge hpos.le
    have hx_hi : |x| ≤ CB + B := by
      have : x ^ 2 ≤ (CB + B) ^ 2 := by nlinarith
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hpos.le]; exact Real.sqrt_le_sqrt this
    exact ⟨hy_lo, hy_hi, hx_hi⟩
  let M : ℝ := CB + B
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hslice_c : ∀ y : ℝ, IsCompact {x : ℝ | (x, y) ∈ K} := fun y =>
    Metric.isCompact_of_isClosed_isBounded
      (hKc.isClosed.preimage (continuous_id.prodMk continuous_const))
      (isBounded_iff_forall_norm_le.mpr ⟨M, fun x hx => (hdisk_bounds _ (hsub hx)).2.2⟩)
  have hslice_fin : ∀ y : ℝ, volume {x : ℝ | (x, y) ∈ K} ≠ ⊤ := fun y =>
    ((measure_mono (t := Icc (-M) M) fun x hx =>
      abs_le.mp (hdisk_bounds _ (hsub hx)).2.2).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hsub_st : horoSteiner K ⊆ hypDisk B := by
    rintro ⟨u, y⟩ ⟨⟨x0, hx0⟩, hu⟩
    let Sy : Set ℝ := {x | (x, y) ∈ K}
    have hSyc := hslice_c y
    have hne : Sy.Nonempty := ⟨x0, hx0⟩
    let a := sInf Sy; let b := sSup Sy
    have ha : a ∈ Sy := hSyc.sInf_mem hne
    have hb : b ∈ Sy := hSyc.sSup_mem hne
    have hL : (volume Sy).toReal / 2 ≤ (b - a) / 2 := by
      have hv : volume Sy ≤ ENNReal.ofReal (b - a) := by
        rw [← Real.volume_Icc]
        exact measure_mono fun x hx => ⟨csInf_le hSyc.bddBelow hx, le_csSup hSyc.bddAbove hx⟩
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (csInf_le hSyc.bddBelow hb))] at htr
      linarith
    have hu_max : |u| ≤ max |a| |b| := by
      have : (b - a) / 2 ≤ max |a| |b| := by
        rcases le_max_iff.mp (le_rfl : max |a| |b| ≤ max |a| |b|) with _ | _ <;>
          linarith [le_abs_self b, neg_le_abs a, le_max_left |a| |b|, le_max_right |a| |b|]
      exact hu.trans (hL.trans this)
    rcases le_total |a| |b| with hab | hba
    · have ⟨hy, hd⟩ := hsub hb
      refine ⟨hy, le_trans ?_ hd⟩
      have husq : u ^ 2 ≤ b ^ 2 := by
        have := hu_max.trans (max_eq_right hab).le
        nlinarith [sq_abs u, sq_abs b, abs_nonneg u]
      dsimp [hypDistSq]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    · have ⟨hy, hd⟩ := hsub ha
      refine ⟨hy, le_trans ?_ hd⟩
      have husq : u ^ 2 ≤ a ^ 2 := by
        have := hu_max.trans (max_eq_left hba).le
        nlinarith [sq_abs u, sq_abs a, abs_nonneg u]
      dsimp [hypDistSq]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hcomp_st : IsCompact (horoSteiner K) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      (isBounded_iff_forall_norm_le.mpr ⟨M, fun p hp => by
        have ⟨_, h2, h3⟩ := hdisk_bounds p (hsub_st hp)
        have h0 := (hsub_st hp).1
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0]
        exact max_le h3 h2⟩)
    refine isSeqClosed_iff_isClosed.mp fun p u hmem hlim => ?_
    have hex : ∃ x, (x, u.2) ∈ K := by
      choose xs hxs using fun n => (hmem n).1
      have hbdd : ∀ n, xs n ∈ Icc (-M) M := fun n =>
        abs_le.mp (hdisk_bounds _ (hsub (hxs n))).2.2
      obtain ⟨x0, -, φ, hφ, hx0⟩ := isCompact_Icc.tendsto_subseq hbdd
      have htp : Tendsto (fun n => (xs (φ n), (p (φ n)).2)) atTop (𝓝 (x0, u.2)) :=
        hx0.prodMk_nhds (((continuous_snd.tendsto u).comp hlim).comp hφ.tendsto_atTop)
      exact ⟨x0, hKc.isClosed.mem_of_tendsto htp (Eventually.of_forall fun n => hxs (φ n))⟩
    refine ⟨hex, ?_⟩
    -- Reverse Fatou on `volume {x | (x, (p n).2) ∈ K} ⊆ [-M, M]`.
    let A : ℕ → Set ℝ := fun n => {x | (x, (p n).2) ∈ K}
    have hlimsup_sub : Filter.limsup A atTop ⊆ {x | (x, u.2) ∈ K} := by
      intro x hx
      rw [mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hx
      have hφ_ex : ∀ k : ℕ, ∃ n ≥ k, x ∈ A n := hx
      choose ns hns_ge hns_mem using hφ_ex
      have htend : Tendsto ns atTop atTop :=
        tendsto_atTop_mono hns_ge tendsto_id
      have htp : Tendsto (fun k => (x, (p (ns k)).2)) atTop (𝓝 (x, u.2)) :=
        tendsto_const_nhds.prodMk_nhds (((continuous_snd.tendsto u).comp hlim).comp htend)
      exact hKc.isClosed.mem_of_tendsto htp (Eventually.of_forall hns_mem)
    have hbound_top : volume (⋃ n, A n) ≠ ⊤ :=
      ((measure_mono (t := Icc (-M) M)
        (iUnion_subset fun n x hx => abs_le.mp (hdisk_bounds _ (hsub hx)).2.2)).trans_lt
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    let Bseq : ℕ → Set ℝ := fun k => ⋃ n ≥ k, A n
    have hBanti : Antitone Bseq := fun k1 k2 hk x hx => by
      simp only [Bseq, mem_iUnion] at hx ⊢
      obtain ⟨n, hn, hxn⟩ := hx; exact ⟨n, hk.trans hn, hxn⟩
    have hBm : ∀ k, NullMeasurableSet (Bseq k) volume := fun _ =>
      (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
        (hslice_c (p n).2).isClosed.measurableSet).nullMeasurableSet
    have hB0fin : volume (Bseq 0) ≠ ⊤ :=
      ne_top_of_le_ne_top hbound_top (measure_mono (iUnion₂_subset fun n _ => subset_iUnion A n))
    have hBinter : (⋂ k, Bseq k) ⊆ {x | (x, u.2) ∈ K} := fun x hx => by
      refine hlimsup_sub ?_
      rw [mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
      intro k; simpa [Bseq] using mem_iInter.mp hx k
    have hBtend := tendsto_measure_iInter_atTop hBm hBanti ⟨0, hB0fin⟩
    suffices ∀ ε > 0, |u.1| ≤ ((volume {x | (x, u.2) ∈ K}).toReal + ε) / 2 by
      by_contra hgt
      let d := |u.1| - (volume {x | (x, u.2) ∈ K}).toReal / 2
      have hd := this d (by dsimp [d]; linarith [not_le.mp hgt])
      dsimp [d] at hd; linarith
    intro ε hε
    have hlt_top : volume (⋂ k, Bseq k) <
        ENNReal.ofReal ((volume {x | (x, u.2) ∈ K}).toReal + ε) := by
      refine (measure_mono hBinter).trans_lt ?_
      have hnn : 0 ≤ (volume {x | (x, u.2) ∈ K}).toReal := ENNReal.toReal_nonneg
      have hlt' : ENNReal.ofReal (volume {x | (x, u.2) ∈ K}).toReal <
          ENNReal.ofReal ((volume {x | (x, u.2) ∈ K}).toReal + ε) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      rwa [ENNReal.ofReal_toReal (hslice_fin u.2)] at hlt'
    obtain ⟨k0, hk0⟩ := (hBtend.eventually (gt_mem_nhds hlt_top)).exists
    have hev : ∀ᶠ n in atTop,
        volume (A n) < ENNReal.ofReal ((volume {x | (x, u.2) ∈ K}).toReal + ε) :=
      Filter.eventually_atTop.mpr ⟨k0, fun n hn =>
        (measure_mono (subset_biUnion_of_mem (u := A) hn)).trans_lt hk0⟩
    have hev_le : ∀ᶠ n in atTop,
        |(p n).1| ≤ ((volume {x | (x, u.2) ∈ K}).toReal + ε) / 2 := by
      filter_upwards [hev] with n hn
      have h1 := (hmem n).2
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le
      rw [ENNReal.toReal_ofReal (by positivity)] at htr
      linarith
    exact le_of_tendsto ((continuous_abs.comp continuous_fst).tendsto u |>.comp hlim) hev_le
  have hdiam_st : ∀ p ∈ horoSteiner K, ∀ q ∈ horoSteiner K, hypDistSq p q ≤ 4 * S ^ 2 := by
    rintro ⟨u1, y1⟩ ⟨⟨x1, hx1⟩, hu1⟩ ⟨u2, y2⟩ ⟨⟨x2, hx2⟩, hu2⟩
    let S1 : Set ℝ := {x | (x, y1) ∈ K}; let S2 : Set ℝ := {x | (x, y2) ∈ K}
    have h1c := hslice_c y1; have h2c := hslice_c y2
    let a1 := sInf S1; let b1 := sSup S1; let a2 := sInf S2; let b2 := sSup S2
    have ha1 : a1 ∈ S1 := h1c.sInf_mem ⟨x1, hx1⟩
    have hb1 : b1 ∈ S1 := h1c.sSup_mem ⟨x1, hx1⟩
    have ha2 : a2 ∈ S2 := h2c.sInf_mem ⟨x2, hx2⟩
    have hb2 : b2 ∈ S2 := h2c.sSup_mem ⟨x2, hx2⟩
    have hL1 : (volume S1).toReal / 2 ≤ (b1 - a1) / 2 := by
      have hv : volume S1 ≤ ENNReal.ofReal (b1 - a1) := by
        rw [← Real.volume_Icc]
        exact measure_mono fun x hx => ⟨csInf_le h1c.bddBelow hx, le_csSup h1c.bddAbove hx⟩
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (csInf_le h1c.bddBelow hb1))] at htr
      linarith
    have hL2 : (volume S2).toReal / 2 ≤ (b2 - a2) / 2 := by
      have hv : volume S2 ≤ ENNReal.ofReal (b2 - a2) := by
        rw [← Real.volume_Icc]
        exact measure_mono fun x hx => ⟨csInf_le h2c.bddBelow hx, le_csSup h2c.bddAbove hx⟩
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (csInf_le h2c.bddBelow hb2))] at htr
      linarith
    have hdiff : |u1 - u2| ≤ max |b1 - a2| |b2 - a1| := by
      have hsum : |u1 - u2| ≤ ((b1 - a2) + (b2 - a1)) / 2 := by
        have := abs_sub u1 u2
        linarith [abs_le.mp hu1, abs_le.mp hu2]
      have : ((b1 - a2) + (b2 - a1)) / 2 ≤ max |b1 - a2| |b2 - a1| := by
        linarith [le_abs_self (b1 - a2), le_abs_self (b2 - a1),
          le_max_left |b1 - a2| |b2 - a1|, le_max_right |b1 - a2| |b2 - a1|]
      exact hsum.trans this
    have hy1 : 0 < y1 := (hsub hx1).1
    have hy2 : 0 < y2 := (hsub hx2).1
    rcases le_total |b1 - a2| |b2 - a1| with hle | hle
    · refine le_trans ?_ (hdiam (b2, y2) hb2 (a1, y1) ha1)
      have hsq : (u1 - u2) ^ 2 ≤ (b2 - a1) ^ 2 := by
        have := hdiff.trans (max_eq_right hle).le
        nlinarith [sq_abs (u1 - u2), sq_abs (b2 - a1), abs_nonneg (u1 - u2)]
      dsimp [hypDistSq]
      rw [mul_comm y2 y1]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    · refine le_trans ?_ (hdiam (b1, y1) hb1 (a2, y2) ha2)
      have hsq : (u1 - u2) ^ 2 ≤ (b1 - a2) ^ 2 := by
        have := hdiff.trans (max_eq_left hle).le
        nlinarith [sq_abs (u1 - u2), sq_abs (b1 - a2), abs_nonneg (u1 - u2)]
      dsimp [hypDistSq]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hfiber_vol : ∀ y : ℝ,
      volume {u : ℝ | (u, y) ∈ horoSteiner K} = volume {x : ℝ | (x, y) ∈ K} := by
    intro y
    by_cases hne : ∃ x, (x, y) ∈ K
    · have heq : {u : ℝ | (u, y) ∈ horoSteiner K} =
          Icc (-((volume {x : ℝ | (x, y) ∈ K}).toReal / 2))
            ((volume {x : ℝ | (x, y) ∈ K}).toReal / 2) := by
        ext u; change ((∃ x, (x, y) ∈ K) ∧ |u| ≤ _) ↔ _
        simp [hne, abs_le]
      rw [heq, Real.volume_Icc]
      have : (volume {x : ℝ | (x, y) ∈ K}).toReal / 2 -
          -((volume {x : ℝ | (x, y) ∈ K}).toReal / 2) =
          (volume {x : ℝ | (x, y) ∈ K}).toReal := by ring
      rw [this, ENNReal.ofReal_toReal (hslice_fin y)]
    · have h1 : {u : ℝ | (u, y) ∈ horoSteiner K} = ∅ := by
        ext u; change ((∃ x, (x, y) ∈ K) ∧ _) ↔ False; simp [hne]
      have h2 : {x : ℝ | (x, y) ∈ K} = ∅ := by
        ext x; change (x, y) ∈ K ↔ False; exact ⟨fun h => hne ⟨x, h⟩, False.elim⟩
      rw [h1, h2]
  have harea_st : hypArea (horoSteiner K) = hypArea K := by
    have hcalc : ∀ A : Set (ℝ × ℝ), MeasurableSet A →
        hypArea A = ∫⁻ y, ENNReal.ofReal ((y ^ 2)⁻¹) * volume {x : ℝ | (x, y) ∈ A} := by
      intro A hAm
      rw [hypArea, ← lintegral_indicator hAm, Measure.volume_eq_prod,
        lintegral_prod_symm _ ((by fun_prop : Measurable fun p : ℝ × ℝ =>
          ENNReal.ofReal ((p.2 ^ 2)⁻¹)).indicator hAm).aemeasurable]
      refine lintegral_congr fun y => ?_
      have hind : (fun x : ℝ => A.indicator (fun p => ENNReal.ofReal ((p.2 ^ 2)⁻¹)) (x, y)) =
          {x : ℝ | (x, y) ∈ A}.indicator (fun _ => ENNReal.ofReal ((y ^ 2)⁻¹)) := by
        ext x; by_cases hx : (x, y) ∈ A
        · have hx' : x ∈ {x : ℝ | (x, y) ∈ A} := hx
          simp [indicator_of_mem hx, indicator_of_mem hx']
        · have hx' : x ∉ {x : ℝ | (x, y) ∈ A} := hx
          simp [indicator_of_notMem hx, indicator_of_notMem hx']
      have hSm : MeasurableSet {x : ℝ | (x, y) ∈ A} :=
        hAm.preimage (measurable_id.prodMk measurable_const)
      rw [hind, lintegral_indicator_const hSm]
    rw [hcalc _ hcomp_st.isClosed.measurableSet, hcalc _ hKc.isClosed.measurableSet]
    exact lintegral_congr fun y => by rw [hfiber_vol y]
  -- Moment inequality `∫_{[-L, L]} x² ≤ ∫_A x²` on every horizontal fiber `y`.
  have hfiber_mom : ∀ (A : Set ℝ), IsCompact A → A ⊆ Icc (-M) M →
      let L := (volume A).toReal / 2
      (∫ u in Icc (-L) L, u ^ 2 ≤ ∫ x in A, x ^ 2) ∧
      (∫ u in Icc (-L) L, u ^ 2 = ∫ x in A, x ^ 2 → volume (A \ Icc (-L) L) = 0) := by
    intro A hAc hAM L
    have hAm : MeasurableSet A := hAc.isClosed.measurableSet
    have hBm : MeasurableSet (Icc (-L) L) := measurableSet_Icc
    have hAfin : volume A ≠ ⊤ :=
      ((measure_mono hAM).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    have hvol_eq : volume (Icc (-L) L) = volume A := by
      rw [Real.volume_Icc, show L - -L = (volume A).toReal by dsimp [L]; ring,
        ENNReal.ofReal_toReal hAfin]
    have hBfin : volume (Icc (-L) L) ≠ ⊤ := hvol_eq ▸ hAfin
    have hdiff_vol : (volume (A \ Icc (-L) L)).toReal = (volume (Icc (-L) L \ A)).toReal := by
      have h1 := measure_inter_add_sdiff (μ := volume) A hBm
      have h2 := measure_inter_add_sdiff (μ := volume) (Icc (-L) L) hAm
      rw [inter_comm (Icc (-L) L) A, hvol_eq] at h2
      have hfin_int : volume (A ∩ Icc (-L) L) ≠ ⊤ :=
        ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left)
      exact congr_arg ENNReal.toReal
        ((ENNReal.add_right_inj hfin_int).mp (h1.trans h2.symm))
    have hintA : IntegrableOn (fun x : ℝ => x ^ 2) A :=
      (continuous_pow 2).continuousOn.integrableOn_compact hAc
    have hintB : IntegrableOn (fun x : ℝ => x ^ 2) (Icc (-L) L) :=
      (continuous_pow 2).continuousOn.integrableOn_Icc
    have hsplitA : ∫ x in A, x ^ 2 =
        (∫ x in A ∩ Icc (-L) L, x ^ 2) + ∫ x in A \ Icc (-L) L, x ^ 2 := by
      rw [← integral_inter_add_sdiff hBm hintA]
    have hsplitB : ∫ x in Icc (-L) L, x ^ 2 =
        (∫ x in A ∩ Icc (-L) L, x ^ 2) + ∫ x in Icc (-L) L \ A, x ^ 2 := by
      rw [inter_comm, ← integral_inter_add_sdiff hAm hintB]
    have hlo : L ^ 2 * (volume (A \ Icc (-L) L)).toReal ≤ ∫ x in A \ Icc (-L) L, x ^ 2 := by
      have : ∫ _ in A \ Icc (-L) L, L ^ 2 = (volume (A \ Icc (-L) L)).toReal * L ^ 2 := by
        simp [Measure.real]
      rw [mul_comm, ← this]
      have hABf : volume (A \ Icc (-L) L) < ⊤ :=
        (ne_top_of_le_ne_top hAfin (measure_mono sdiff_subset)).lt_top
      exact setIntegral_mono_on (integrableOn_const (hs := hABf.ne)) (hintA.mono_set sdiff_subset)
        (hAm.diff hBm) fun x hxm => by
          have hx := hxm.2
          have hgt : L < |x| := not_le.mp fun h => hx (abs_le.mp h)
          have hL0 : 0 ≤ L := by dsimp [L]; positivity
          nlinarith [sq_abs x]
    have hhi : ∫ x in Icc (-L) L \ A, x ^ 2 ≤ L ^ 2 * (volume (Icc (-L) L \ A)).toReal := by
      have : ∫ _ in Icc (-L) L \ A, L ^ 2 = (volume (Icc (-L) L \ A)).toReal * L ^ 2 := by
        simp [Measure.real]
      rw [mul_comm, ← this]
      have hBAf : volume (Icc (-L) L \ A) < ⊤ :=
        (ne_top_of_le_ne_top hBfin (measure_mono sdiff_subset)).lt_top
      exact setIntegral_mono_on (hintB.mono_set sdiff_subset) (integrableOn_const (hs := hBAf.ne))
        (hBm.diff hAm) fun x hxm => by
          have hx := hxm.1
          have hle : |x| ≤ L := abs_le.mpr hx
          nlinarith [sq_abs x, abs_nonneg x]
    have hgap : 0 ≤ (∫ x in A \ Icc (-L) L, (x ^ 2 - L ^ 2)) :=
      setIntegral_nonneg (hAm.diff hBm) fun x hxm => by
        have hx := hxm.2
        have hgt : L < |x| := not_le.mp fun h => hx (abs_le.mp h)
        have hL0 : 0 ≤ L := by dsimp [L]; positivity
        nlinarith [sq_abs x]
    have hgap_eq : (∫ x in A \ Icc (-L) L, (x ^ 2 - L ^ 2)) =
        (∫ x in A \ Icc (-L) L, x ^ 2) - L ^ 2 * (volume (A \ Icc (-L) L)).toReal := by
      have hABf : volume (A \ Icc (-L) L) < ⊤ :=
        (ne_top_of_le_ne_top hAfin (measure_mono sdiff_subset)).lt_top
      rw [integral_sub (hintA.mono_set sdiff_subset) (integrableOn_const (hs := hABf.ne))]
      simp [Measure.real, mul_comm]
    have hlo' : L ^ 2 * (volume (Icc (-L) L \ A)).toReal ≤ ∫ x in A \ Icc (-L) L, x ^ 2 := by
      rwa [← hdiff_vol]
    have hgoal1 : ∫ x in Icc (-L) L, x ^ 2 ≤ ∫ x in A, x ^ 2 := by linarith
    refine ⟨hgoal1, fun heq => ?_⟩
    have heq' : ∫ x in Icc (-L) L, x ^ 2 = ∫ x in A, x ^ 2 := heq
    have hzero : ∫ x in A \ Icc (-L) L, (x ^ 2 - L ^ 2) = 0 := by
      have : L ^ 2 * (volume (Icc (-L) L \ A)).toReal = L ^ 2 * (volume (A \ Icc (-L) L)).toReal :=
        by rw [hdiff_vol]
      linarith
    have hABf' : volume (A \ Icc (-L) L) < ⊤ :=
      (ne_top_of_le_ne_top hAfin (measure_mono sdiff_subset)).lt_top
    have hint_diff : IntegrableOn (fun x : ℝ => x ^ 2 - L ^ 2) (A \ Icc (-L) L) :=
      (hintA.mono_set sdiff_subset).sub (integrableOn_const (hs := hABf'.ne))
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem (hAm.diff hBm) fun x hxm => by
        have hx := hxm.2
        have hgt : L < |x| := not_le.mp fun h => hx (abs_le.mp h)
        have hL0 : 0 ≤ L := by dsimp [L]; positivity
        have hsq : L ^ 2 < x ^ 2 := by nlinarith [sq_abs x]
        exact sub_nonneg.mpr hsq.le) hint_diff).mp hzero
    have hpos_on : ∀ x ∈ A \ Icc (-L) L, x ^ 2 - L ^ 2 ≠ 0 := fun x hxm => by
      have hx := hxm.2
      have hgt : L < |x| := not_le.mp fun h => hx (abs_le.mp h)
      have hL0 : 0 ≤ L := by dsimp [L]; positivity
      have : L ^ 2 < x ^ 2 := by nlinarith [sq_abs x]
      linarith
    rw [Filter.EventuallyEq, ae_restrict_iff' (hAm.diff hBm)] at hae0
    have : ∀ᵐ x ∂volume, x ∉ A \ Icc (-L) L := by
      filter_upwards [hae0] with x hx hmem
      exact hpos_on x hmem (hx hmem)
    exact measure_mono_null (fun x (hx : x ∈ A \ Icc (-L) L) =>
      show ¬ x ∉ A \ Icc (-L) L from fun h => h hx) (ae_iff.mp this)
  -- Integrate the horizontal fiber moment inequality against `y⁻³ dy`.
  have hint_fn : ∀ A : Set (ℝ × ℝ), IsCompact A → A ⊆ hypDisk B →
      Integrable (A.indicator fun p : ℝ × ℝ => p.1 ^ 2 / p.2 ^ 3) ∧
      (∫ p in A, p.1 ^ 2 / p.2 ^ 3) =
        ∫ y : ℝ, (if 0 < y then (∫ x in {x | (x, y) ∈ A}, x ^ 2) / y ^ 3 else 0) := by
    intro A hAc hAd
    have hcontA : ContinuousOn (fun p : ℝ × ℝ => p.1 ^ 2 / p.2 ^ 3) A :=
      (continuous_fst.pow 2).continuousOn.div (continuous_snd.pow 3).continuousOn
        fun p hp => pow_ne_zero 3 (hAd hp).1.ne'
    have hi : Integrable (A.indicator fun p : ℝ × ℝ => p.1 ^ 2 / p.2 ^ 3) :=
      (hcontA.integrableOn_compact hAc).integrable_indicator hAc.isClosed.measurableSet
    refine ⟨hi, ?_⟩
    rw [← integral_indicator hAc.isClosed.measurableSet, Measure.volume_eq_prod,
      integral_prod_symm _ hi]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; by_cases hy : 0 < y
    · rw [if_pos hy]
      have hind : (fun x : ℝ => A.indicator (fun p : ℝ × ℝ => p.1 ^ 2 / p.2 ^ 3) (x, y)) =
          fun x => ({x : ℝ | (x, y) ∈ A}.indicator fun s : ℝ => s ^ 2) x / y ^ 3 := by
        ext x; by_cases hx : (x, y) ∈ A
        · have hx' : x ∈ {x : ℝ | (x, y) ∈ A} := hx
          simp [indicator_of_mem hx, indicator_of_mem hx']
        · have hx' : x ∉ {x : ℝ | (x, y) ∈ A} := hx
          simp [indicator_of_notMem hx, indicator_of_notMem hx']
      have hSm : MeasurableSet {x : ℝ | (x, y) ∈ A} :=
        hAc.isClosed.measurableSet.preimage (measurable_id.prodMk measurable_const)
      simp_rw [hind]; rw [integral_div, integral_indicator hSm]
    · rw [if_neg hy]
      have : (fun x : ℝ => A.indicator (fun p : ℝ × ℝ => p.1 ^ 2 / p.2 ^ 3) (x, y)) =
          fun _ => 0 := by
        ext x; exact indicator_of_notMem (show (x, y) ∉ A from fun hx => hy (hAd hx).1) _
      simp [this]
  let gSt : ℝ → ℝ := fun y =>
    if 0 < y then (∫ u in {u | (u, y) ∈ horoSteiner K}, u ^ 2) / y ^ 3 else 0
  let gK : ℝ → ℝ := fun y =>
    if 0 < y then (∫ x in {x | (x, y) ∈ K}, x ^ 2) / y ^ 3 else 0
  have hg_le : ∀ y, gSt y ≤ gK y := by
    intro y; dsimp only [gSt, gK]
    by_cases hy : 0 < y
    · rw [if_pos hy, if_pos hy]
      apply div_le_div_of_nonneg_right _ (by positivity)
      by_cases hne : ∃ x, (x, y) ∈ K
      · let L := (volume {x : ℝ | (x, y) ∈ K}).toReal / 2
        have heq : {u : ℝ | (u, y) ∈ horoSteiner K} = Icc (-L) L := by
          ext u; change ((∃ x, (x, y) ∈ K) ∧ |u| ≤ L) ↔ _; simp [hne, abs_le]
        rw [heq]
        exact (hfiber_mom _ (hslice_c y)
          (fun x hx => abs_le.mp (hdisk_bounds _ (hsub hx)).2.2)).1
      · have h1 : {u : ℝ | (u, y) ∈ horoSteiner K} = ∅ := by
          ext u; change ((∃ x, (x, y) ∈ K) ∧ _) ↔ False; simp [hne]
        have h2 : {x : ℝ | (x, y) ∈ K} = ∅ := by
          ext x; change (x, y) ∈ K ↔ False; exact ⟨fun h => hne ⟨x, h⟩, False.elim⟩
        simp [h1, h2]
    · simp [hy]
  have hint_gSt : Integrable gSt := by
    have hi := (hint_fn _ hcomp_st hsub_st).1
    rw [Measure.volume_eq_prod] at hi
    refine hi.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
    dsimp only [gSt]
    by_cases hy : 0 < y
    · rw [if_pos hy]
      have hind : (fun x : ℝ => (horoSteiner K).indicator
          (fun p : ℝ × ℝ => p.1 ^ 2 / p.2 ^ 3) (x, y)) =
          fun x => ({x : ℝ | (x, y) ∈ horoSteiner K}.indicator fun s : ℝ => s ^ 2) x / y ^ 3 := by
        ext x; by_cases hx : (x, y) ∈ horoSteiner K
        · have hx' : x ∈ {x : ℝ | (x, y) ∈ horoSteiner K} := hx
          simp [indicator_of_mem hx, indicator_of_mem hx']
        · have hx' : x ∉ {x : ℝ | (x, y) ∈ horoSteiner K} := hx
          simp [indicator_of_notMem hx, indicator_of_notMem hx']
      have hSm : MeasurableSet {x : ℝ | (x, y) ∈ horoSteiner K} :=
        hcomp_st.isClosed.measurableSet.preimage (measurable_id.prodMk measurable_const)
      simp_rw [hind]; rw [integral_div, integral_indicator hSm]
    · rw [if_neg hy]
      have : (fun x : ℝ => (horoSteiner K).indicator
          (fun p : ℝ × ℝ => p.1 ^ 2 / p.2 ^ 3) (x, y)) = fun _ => 0 := by
        ext x;
        exact indicator_of_notMem (show (x, y) ∉ horoSteiner K from fun hx => hy (hsub_st hx).1) _
      simp [this]
  have hint_gK : Integrable gK := by
    have hi := (hint_fn _ hKc hsub).1
    rw [Measure.volume_eq_prod] at hi
    refine hi.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
    dsimp only [gK]
    by_cases hy : 0 < y
    · rw [if_pos hy]
      have hind : (fun x : ℝ => K.indicator (fun p : ℝ × ℝ => p.1 ^ 2 / p.2 ^ 3) (x, y)) =
          fun x => ({x : ℝ | (x, y) ∈ K}.indicator fun s : ℝ => s ^ 2) x / y ^ 3 := by
        ext x; by_cases hx : (x, y) ∈ K
        · have hx' : x ∈ {x : ℝ | (x, y) ∈ K} := hx
          simp [indicator_of_mem hx, indicator_of_mem hx']
        · have hx' : x ∉ {x : ℝ | (x, y) ∈ K} := hx
          simp [indicator_of_notMem hx, indicator_of_notMem hx']
      have hSm : MeasurableSet {x : ℝ | (x, y) ∈ K} :=
        hKc.isClosed.measurableSet.preimage (measurable_id.prodMk measurable_const)
      simp_rw [hind]; rw [integral_div, integral_indicator hSm]
    · rw [if_neg hy]
      have : (fun x : ℝ => K.indicator (fun p : ℝ × ℝ => p.1 ^ 2 / p.2 ^ 3) (x, y)) =
          fun _ => 0 := by
        ext x; exact indicator_of_notMem (show (x, y) ∉ K from fun hx => hy (hsub hx).1) _
      simp [this]
  have hmom_le : ∫ p in horoSteiner K, p.1 ^ 2 / p.2 ^ 3 ≤ ∫ p in K, p.1 ^ 2 / p.2 ^ 3 := by
    rw [(hint_fn _ hcomp_st hsub_st).2, (hint_fn _ hKc hsub).2]
    exact integral_mono hint_gSt hint_gK hg_le
  have hmom_eq : ∫ p in horoSteiner K, p.1 ^ 2 / p.2 ^ 3 = ∫ p in K, p.1 ^ 2 / p.2 ^ 3 →
      hypArea (K \ (fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' K) = 0 := by
    intro heq
    rw [(hint_fn _ hcomp_st hsub_st).2, (hint_fn _ hKc hsub).2] at heq
    have hdiff0 : ∫ y, (gK y - gSt y) = 0 := by
      rw [integral_sub hint_gK hint_gSt]; linarith
    have hae_y : gK - gSt =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun y => sub_nonneg.mpr (hg_le y))
        (hint_gK.sub hint_gSt)).mp hdiff0
    have hslice_sym : ∀ᵐ y ∂volume, volume {x : ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K} = 0 := by
      filter_upwards [hae_y] with y hy
      change gK y - gSt y = 0 at hy
      by_cases hypos : 0 < y
      · by_cases hne : ∃ x, (x, y) ∈ K
        · let A : Set ℝ := {x | (x, y) ∈ K}
          let L : ℝ := (volume A).toReal / 2
          have heq_st : {u : ℝ | (u, y) ∈ horoSteiner K} = Icc (-L) L := by
            ext u; change ((∃ x, (x, y) ∈ K) ∧ |u| ≤ L) ↔ _; simp [hne, abs_le]
          dsimp only [gK, gSt] at hy
          rw [if_pos hypos, if_pos hypos, heq_st] at hy
          have hint_eq : ∫ u in Icc (-L) L, u ^ 2 = ∫ x in A, x ^ 2 := by
            have : (∫ x in A, x ^ 2) / y ^ 3 = (∫ u in Icc (-L) L, u ^ 2) / y ^ 3 := by linarith
            exact (div_left_inj' (pow_ne_zero 3 hypos.ne')).mp this.symm
          have hAB0 : volume (A \ Icc (-L) L) = 0 :=
            (hfiber_mom A (hslice_c y)
              (fun x hx => abs_le.mp (hdisk_bounds _ (hsub hx)).2.2)).2 hint_eq
          have hBA0 : volume (Icc (-L) L \ A) = 0 := by
            have h1 := measure_inter_add_sdiff (μ := volume) A (measurableSet_Icc (a := -L) (b :=
              L))
            have h2 := measure_inter_add_sdiff (μ := volume) (Icc (-L) L)
              (hslice_c y).isClosed.measurableSet
            have hveq : volume (Icc (-L) L) = volume A := by
              rw [Real.volume_Icc, show L - -L = (volume A).toReal by dsimp [L]; ring,
                ENNReal.ofReal_toReal (hslice_fin y)]
            rw [inter_comm (Icc (-L) L) A, hveq, ← h1, hAB0, add_zero] at h2
            have hfin : volume (A ∩ Icc (-L) L) ≠ ⊤ :=
              ne_top_of_le_ne_top (hslice_fin y) (measure_mono inter_subset_left)
            exact (ENNReal.add_right_inj hfin).mp (by simpa using h2)
          have hsub_diff : {x : ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K} ⊆
              (A \ Icc (-L) L) ∪ ((fun x : ℝ => -x) ⁻¹' (Icc (-L) L \ A)) := by
            intro x ⟨hxK, hnxK⟩
            by_cases hxL : x ∈ Icc (-L) L
            · exact Or.inr ⟨⟨by linarith [hxL.2], by linarith [hxL.1]⟩, hnxK⟩
            · exact Or.inl ⟨hxK, hxL⟩
          refine measure_mono_null hsub_diff (measure_union_null hAB0 ?_)
          rwa [(Measure.measurePreserving_neg volume).measure_preimage (measurableSet_Icc.diff
            (hslice_c y).isClosed.measurableSet).nullMeasurableSet]
        · have : {x : ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K} = ∅ := by
            ext x; change ((x, y) ∈ K ∧ _) ↔ False; exact ⟨fun h => hne ⟨x, h.1⟩, False.elim⟩
          simp [this]
      · have : {x : ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K} = ∅ := by
          ext x; change ((x, y) ∈ K ∧ _) ↔ False
          exact ⟨fun h => hypos (hsub h.1).1, False.elim⟩
        simp [this]
    let Dset : Set (ℝ × ℝ) := K \ (fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' K
    have hDm : MeasurableSet Dset :=
      hKc.isClosed.measurableSet.diff
        (hKc.isClosed.measurableSet.preimage (measurable_fst.neg.prodMk measurable_snd))
    rw [hypArea, ← lintegral_indicator hDm, Measure.volume_eq_prod,
      lintegral_prod_symm _ ((by fun_prop : Measurable fun p : ℝ × ℝ =>
        ENNReal.ofReal ((p.2 ^ 2)⁻¹)).indicator hDm).aemeasurable]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hslice_sym] with y hy0
    have hind : (fun x : ℝ => Dset.indicator (fun p => ENNReal.ofReal ((p.2 ^ 2)⁻¹)) (x, y)) =
        {x : ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K}.indicator (fun _ => ENNReal.ofReal ((y ^ 2)⁻¹)) := by
      ext x; by_cases hx : (x, y) ∈ Dset
      · have hx' : x ∈ {x : ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K} := hx
        simp [indicator_of_mem hx, indicator_of_mem hx']
      · have hx' : x ∉ {x : ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K} := hx
        simp [indicator_of_notMem hx, indicator_of_notMem hx']
    have hSm : MeasurableSet {x : ℝ | (x, y) ∈ K ∧ (-x, y) ∉ K} :=
      hDm.preimage (measurable_id.prodMk measurable_const)
    rw [hind, lintegral_indicator_const hSm, hy0, mul_zero]
  clear hfiber_vol hdisk_bounds; exact ⟨hcomp_st, hsub_st, hdiam_st, harea_st, hmom_le, hmom_eq⟩

private lemma abs_infDist_sub_le {α : Type*} [PseudoMetricSpace α] (x y : α) (s : Set α) :
    |Metric.infDist x s - Metric.infDist y s| ≤ dist x y :=
  abs_sub_le_iff.mpr ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := s)],
    by rw [dist_comm]; linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := s)]⟩

/-- Sequential Blaschke selection inside a compact subset of `ℝ × ℝ`. -/
private lemma blaschke_subseq_2d {X : Set (ℝ × ℝ)} (hXc : IsCompact X)
    (K : ℕ → Set (ℝ × ℝ)) (_hKc : ∀ n, IsCompact (K n))
    (hKne : ∀ n, (K n).Nonempty) (hKX : ∀ n, K n ⊆ X) :
    ∃ (K0 : Set (ℝ × ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ IsCompact K0 ∧ K0.Nonempty ∧ K0 ⊆ X ∧
      (∀ ε > 0, ∀ᶠ n in atTop, K (φ n) ⊆ Metric.thickening ε K0 ∧
        K0 ⊆ Metric.thickening ε (K (φ n))) := by
  obtain ⟨RX, hRX⟩ := isBounded_iff_forall_norm_le.mp hXc.isBounded
  let D : ℝ := max (2 * RX + 1) 1
  -- Restrict `infDist (q.1, q.2) (K n)` to rational points in `[-RX-1, RX+1]²`.
  let Q : Type := {q : ℚ × ℚ // |(q.1 : ℝ)| ≤ max RX 0 + 1 ∧ |(q.2 : ℝ)| ≤ max RX 0 + 1}
  have : Countable Q := Subtype.countable
  let f : ℕ → Q → ℝ := fun n q => Metric.infDist ((q.1.1 : ℝ), (q.1.2 : ℝ)) (K n)
  have hf_mem : ∀ n q, f n q ∈ Icc (0 : ℝ) (4 * D) := by
    intro n q
    refine ⟨Metric.infDist_nonneg, ?_⟩
    obtain ⟨p, hp⟩ := hKne n
    refine (Metric.infDist_le_dist_of_mem hp).trans ?_
    rw [dist_eq_norm, Prod.norm_def]
    have hpX := hRX p (hKX n hp)
    rw [Prod.norm_def] at hpX
    have h1 : |(q.1.1 : ℝ) - p.1| ≤ 4 * D := by
      have htr := abs_sub_le (q.1.1 : ℝ) 0 p.1
      rw [sub_zero, zero_sub, abs_neg] at htr
      have ha := q.2.1; have hb : |p.1| ≤ RX :=
        (le_max_left |p.1| |p.2|).trans (by simpa [Real.norm_eq_abs] using hpX)
      have hD1 : 2 * RX + 1 ≤ D := le_max_left _ _
      have hD2 : 1 ≤ D := le_max_right _ _
      rcases le_total 0 RX with hR0 | hR0
      · have hm : max RX 0 = RX := max_eq_left hR0; linarith
      · have hm : max RX 0 = 0 := max_eq_right hR0; linarith
    have h2 : |(q.1.2 : ℝ) - p.2| ≤ 4 * D := by
      have htr := abs_sub_le (q.1.2 : ℝ) 0 p.2
      rw [sub_zero, zero_sub, abs_neg] at htr
      have ha := q.2.2; have hb : |p.2| ≤ RX :=
        (le_max_right |p.1| |p.2|).trans (by simpa [Real.norm_eq_abs] using hpX)
      have hD1 : 2 * RX + 1 ≤ D := le_max_left _ _
      have hD2 : 1 ≤ D := le_max_right _ _
      rcases le_total 0 RX with hR0 | hR0
      · have hm : max RX 0 = RX := max_eq_left hR0; linarith
      · have hm : max RX 0 = 0 := max_eq_right hR0; linarith
    exact max_le h1 h2
  have hseq : IsSeqCompact (Set.pi univ fun _ : Q => Icc (0 : ℝ) (4 * D)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).isSeqCompact
  obtain ⟨g, -, φ, hφ, hg⟩ := hseq fun n => fun q _ => hf_mem n q
  rw [tendsto_pi_nhds] at hg
  -- Extend uniformly to `X` by 1-Lipschitz of `infDist`.
  have hQ_approx : ∀ x ∈ X, ∀ δ > 0, ∃ q : Q, dist x ((q.1.1 : ℝ), (q.1.2 : ℝ)) < δ := by
    intro x hx δ hδ
    have hxB := hRX x hx; rw [Prod.norm_def] at hxB
    have hδ' : 0 < min δ 1 := lt_min hδ zero_lt_one
    obtain ⟨q1, hq1⟩ := exists_rat_btwn (show x.1 - min δ 1 < x.1 + min δ 1 by linarith)
    obtain ⟨q2, hq2⟩ := exists_rat_btwn (show x.2 - min δ 1 < x.2 + min δ 1 by linarith)
    have ha1 : |(q1 : ℝ) - x.1| < min δ 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have ha2 : |(q2 : ℝ) - x.2| < min δ 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hq1B : |(q1 : ℝ)| ≤ max RX 0 + 1 := by
      have htr1 := abs_sub_le (q1 : ℝ) x.1 0; rw [sub_zero, sub_zero] at htr1
      have hxb : |x.1| ≤ max RX 0 :=
        ((le_max_left |x.1| |x.2|).trans (by simpa [Real.norm_eq_abs] using hxB)).trans (le_max_left
          RX 0)
      linarith [ha1.le, min_le_right δ 1]
    have hq2B : |(q2 : ℝ)| ≤ max RX 0 + 1 := by
      have htr2 := abs_sub_le (q2 : ℝ) x.2 0; rw [sub_zero, sub_zero] at htr2
      have hxb : |x.2| ≤ max RX 0 :=
        ((le_max_right |x.1| |x.2|).trans (by simpa [Real.norm_eq_abs] using hxB)).trans
          (le_max_left RX 0)
      linarith [ha2.le, min_le_right δ 1]
    refine ⟨⟨(q1, q2), hq1B, hq2B⟩, ?_⟩
    rw [dist_eq_norm, Prod.norm_def]
    exact max_lt
      (by change |x.1 - (q1 : ℝ)| < δ; rw [abs_sub_comm]; exact ha1.trans_le (min_le_left _ _))
      (by change |x.2 - (q2 : ℝ)| < δ; rw [abs_sub_comm]; exact ha2.trans_le (min_le_left _ _))
  have hcauchy : ∀ x ∈ X, CauchySeq (fun n => Metric.infDist x (K (φ n))) := by
    intro x hx
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨q, hq⟩ := hQ_approx x hx (ε / 3) (by linarith)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hg q).cauchySeq (ε / 3) (by linarith)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := abs_infDist_sub_le x ((q.1.1 : ℝ), (q.1.2 : ℝ)) (K (φ m))
    have h2 := abs_infDist_sub_le x ((q.1.1 : ℝ), (q.1.2 : ℝ)) (K (φ n))
    have h3 := hN m hm n hn
    rw [Real.dist_eq] at h3 ⊢
    change |f (φ m) q - f (φ n) q| < ε / 3 at h3
    have := abs_sub_le (Metric.infDist x (K (φ m))) (f (φ m) q) (Metric.infDist x (K (φ n)))
    have := abs_sub_le (f (φ m) q) (f (φ n) q) (Metric.infDist x (K (φ n)))
    dsimp [f] at *
    linarith [abs_sub_comm (Metric.infDist ((q.1.1 : ℝ), (q.1.2 : ℝ)) (K (φ n)))
      (Metric.infDist x (K (φ n)))]
  let G : ℝ × ℝ → ℝ := fun x => limUnder atTop (fun n => Metric.infDist x (K (φ n)))
  have hG_tend : ∀ x ∈ X, Tendsto (fun n => Metric.infDist x (K (φ n))) atTop (𝓝 (G x)) :=
    fun x hx => (hcauchy x hx).tendsto_limUnder
  clear hf_mem hcauchy; have hG_lip : ∀ x ∈ X, ∀ y ∈ X, |G x - G y| ≤ dist x y := by
    intro x hx y hy
    exact le_of_tendsto
      (continuous_abs.continuousAt.tendsto.comp ((hG_tend x hx).sub (hG_tend y hy)))
      (Eventually.of_forall fun n => abs_infDist_sub_le x y (K (φ n)))
  have hG_unif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ X, |Metric.infDist x (K (φ n)) - G x| < ε := by
    intro ε hε
    obtain ⟨F, hFcov⟩ := hXc.elim_nhds_subcover' (fun x _ => Metric.ball x (ε / 3))
      (fun x _ => Metric.ball_mem_nhds x (by linarith))
    have hev : ∀ x : F, ∀ᶠ n in atTop, |Metric.infDist x.1.1 (K (φ n)) - G x.1.1| < ε / 3 :=
      fun x =>
      by simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (hG_tend x.1.1 x.1.2)) (ε / 3) (by
        linarith)
    filter_upwards [eventually_all.mpr hev] with n hn x hx
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hFcov hx)
    have hxy' : dist x y.1 < ε / 3 := Metric.mem_ball.mp hxy
    have h1 := abs_le.mp (abs_infDist_sub_le x y.1 (K (φ n)))
    have h2 := abs_le.mp (hG_lip x hx y.1 y.2)
    have h3 : |Metric.infDist y.1 (K (φ n)) - G y.1| < ε / 3 := hn ⟨y, hyF⟩
    rw [abs_lt] at h3 ⊢; constructor <;> linarith
  let K0 : Set (ℝ × ℝ) := {x ∈ X | G x = 0}
  have hK0c : IsCompact K0 := by
    refine hXc.of_isClosed_subset ?_ fun x hx => hx.1
    refine isSeqClosed_iff_isClosed.mp fun p u hp hpu => ?_
    have huX : u ∈ X := hXc.isClosed.mem_of_tendsto hpu (Eventually.of_forall fun n => (hp n).1)
    refine ⟨huX, le_antisymm ?_ (ge_of_tendsto (hG_tend u huX)
      (Eventually.of_forall fun _ => Metric.infDist_nonneg))⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hpu) ε hε
    have := hG_lip u huX (p n) (hp n).1
    rw [(hp n).2, sub_zero] at this; rw [zero_add]
    exact (le_abs_self _).trans (this.trans (by rw [dist_comm]; exact (hn n le_rfl).le))
  have hK0ne : K0.Nonempty := by
    choose ps hps using fun n => hKne (φ n)
    obtain ⟨x0, hx0, ψ, hψ, hlim⟩ := hXc.tendsto_subseq fun n => hKX (φ n) (hps n)
    refine ⟨x0, hx0, le_antisymm ?_ (ge_of_tendsto (hG_tend x0 hx0)
      (Eventually.of_forall fun _ => Metric.infDist_nonneg))⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := ((hG_tend x0 hx0).comp hψ.tendsto_atTop)
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp h1) (ε / 2) (by linarith)
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (by linarith)
    let N := max N1 N2
    have ha := hN1 N (le_max_left _ _)
    have hb := hN2 N (le_max_right _ _)
    have hc : Metric.infDist x0 (K (φ (ψ N))) ≤ dist x0 (ps (ψ N)) :=
      Metric.infDist_le_dist_of_mem (hps (ψ N))
    rw [Real.dist_eq] at ha; rw [dist_comm] at hb
    dsimp at ha hb
    linarith [abs_lt.mp ha]
  refine ⟨K0, φ, hφ, hK0c, hK0ne, fun x hx => hx.1, fun ε hε => ?_⟩
  have h1 : ∀ᶠ n in atTop, K0 ⊆ Metric.thickening ε (K (φ n)) := by
    filter_upwards [hG_unif (ε / 2) (by linarith)] with n hn x ⟨hxX, hx0⟩
    rw [Metric.mem_thickening_iff_infDist_lt (hKne (φ n))]
    have := hn x hxX; rw [hx0, sub_zero] at this
    linarith [abs_lt.mp this]
  have h2 : ∀ᶠ n in atTop, K (φ n) ⊆ Metric.thickening ε K0 := by
    by_cases hcompl : (X \ Metric.thickening ε K0).Nonempty
    · have hcc : IsCompact (X \ Metric.thickening ε K0) :=
        hXc.diff Metric.isOpen_thickening
      have hGcont : ContinuousOn G X := fun x hx =>
        Metric.continuousWithinAt_iff.mpr fun δ hδ =>
          ⟨δ, hδ, fun y hy hxy => by rw [Real.dist_eq]; exact (hG_lip y hy x hx).trans_lt hxy⟩
      obtain ⟨z, ⟨hzX, hzn⟩, hzmin⟩ := hcc.exists_isMinOn hcompl (hGcont.mono sdiff_subset)
      have hGz : 0 < G z := lt_of_le_of_ne
        (ge_of_tendsto (hG_tend z hzX) (Eventually.of_forall fun _ => Metric.infDist_nonneg))
        fun h0 => hzn (Metric.mem_thickening_iff.mpr ⟨z, ⟨hzX, h0.symm⟩, by simpa using hε⟩)
      filter_upwards [hG_unif (G z / 2) (by linarith)] with n hn x hxK
      by_contra hxn
      have hmin : G z ≤ G x := hzmin ⟨hKX (φ n) hxK, hxn⟩
      have hd0 : Metric.infDist x (K (φ n)) = 0 := Metric.infDist_zero_of_mem hxK
      have := hn x (hKX (φ n) hxK); rw [hd0, zero_sub, abs_neg] at this
      linarith [abs_lt.mp this]
    · exact Eventually.of_forall fun n x hxK => by
        by_contra hxn; exact hcompl ⟨x, hKX (φ n) hxK, hxn⟩
  clear hK0c hG_tend hG_lip hG_unif; exact h2.and h1

/-- Change-of-variables invariance of hyperbolic area under `z ↦ (z - 1) / (z + 1)`. -/
private noncomputable def hypRot (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 ^ 2 + p.2 ^ 2 - 1) / ((p.1 + 1) ^ 2 + p.2 ^ 2),
   2 * p.2 / ((p.1 + 1) ^ 2 + p.2 ^ 2))

private noncomputable def hypRotInv (q : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - q.1 ^ 2 - q.2 ^ 2) / ((1 - q.1) ^ 2 + q.2 ^ 2),
   2 * q.2 / ((1 - q.1) ^ 2 + q.2 ^ 2))

private lemma hypRot_left {p : ℝ × ℝ} (hp : 0 < p.2) : hypRotInv (hypRot p) = p := by
  have hd : (p.1 + 1) ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  have hsum : (1 - (hypRot p).1) ^ 2 + (hypRot p).2 ^ 2 = 4 / ((p.1 + 1) ^ 2 + p.2 ^ 2) := by
    dsimp [hypRot]; field_simp; ring
  ext <;> dsimp only [hypRotInv] <;> rw [hsum] <;> dsimp only [hypRot] <;> field_simp <;> ring

private lemma hypRot_right {q : ℝ × ℝ} (hq : 0 < q.2) : hypRot (hypRotInv q) = q := by
  have hd : (1 - q.1) ^ 2 + q.2 ^ 2 ≠ 0 := by positivity
  have hsum : ((hypRotInv q).1 + 1) ^ 2 + (hypRotInv q).2 ^ 2 = 4 / ((1 - q.1) ^ 2 + q.2 ^ 2) := by
    dsimp [hypRotInv]; field_simp; ring
  ext <;> dsimp only [hypRot] <;> rw [hsum] <;> dsimp only [hypRotInv] <;> field_simp <;> ring

private lemma hypRot_lintegral (A : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ≥0∞) (hAm : MeasurableSet A)
    (hAp : ∀ p ∈ A, 0 < p.2) :
    ∫⁻ q in hypRot '' A, g q * ENNReal.ofReal ((q.2 ^ 2)⁻¹) =
      ∫⁻ p in A, g (hypRot p) * ENNReal.ofReal ((p.2 ^ 2)⁻¹) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let drot : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p =>
    let D := (p.1 + 1) ^ 2 + p.2 ^ 2
    let a := 2 * ((p.1 + 1) ^ 2 - p.2 ^ 2) / D ^ 2
    let b := 4 * (p.1 + 1) * p.2 / D ^ 2
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a, -b) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (b, a)
  have hrotd : ∀ p ∈ A, HasFDerivAt hypRot (drot p) p := fun p hp => by
    have := hAp p hp
    have hD : (p.1 + 1) ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
    have hDd : HasFDerivAt (fun q : ℝ × ℝ => (q.1 + 1) ^ 2 + q.2 ^ 2)
        ((2 * (p.1 + 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (((hfst.add (hasFDerivAt_const (1 : ℝ) p)).pow 2).add (hsnd.pow 2)).congr_fderiv
        (ContinuousLinearMap.ext fun q => by simp [mul_add])
    have hn1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 - 1)
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (((hfst.pow 2).add (hsnd.pow 2)).sub (hasFDerivAt_const (1 : ℝ) p)).congr_fderiv
        (ContinuousLinearMap.ext fun q => by simp)
    have hn2 := hsnd.const_mul (2 : ℝ)
    have hDinv : HasFDerivAt (fun q : ℝ × ℝ => ((q.1 + 1) ^ 2 + q.2 ^ 2)⁻¹)
        (-(((p.1 + 1) ^ 2 + p.2 ^ 2) ^ 2)⁻¹ • ((2 * (p.1 + 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      ((hasDerivAt_inv hD).comp_hasFDerivAt p hDd).congr_fderiv
        (ContinuousLinearMap.ext fun q => by simp)
    have hroteq : hypRot = fun q : ℝ × ℝ =>
        ((q.1 ^ 2 + q.2 ^ 2 - 1) * ((q.1 + 1) ^ 2 + q.2 ^ 2)⁻¹,
         2 * q.2 * ((q.1 + 1) ^ 2 + q.2 ^ 2)⁻¹) := by ext q <;> simp [hypRot, div_eq_mul_inv]
    rw [hroteq]
    exact ((hn1.mul hDinv).prodMk (hn2.mul hDinv)).congr_fderiv
      (ContinuousLinearMap.ext fun q => by ext <;> simp [drot] <;> field_simp <;> ring)
  have hdet : ∀ p ∈ A, |(drot p).det| * (((hypRot p).2 ^ 2)⁻¹) = (p.2 ^ 2)⁻¹ := fun p hp => by
    have hyp := hAp p hp
    have hD : 0 < (p.1 + 1) ^ 2 + p.2 ^ 2 := by positivity
    let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
      Module.Basis.ofEquivFun
        { toFun := fun q i => if i = 0 then q.1 else q.2
          invFun := fun f => (f 0, f 1)
          left_inv := fun q => by simp
          right_inv := fun f => by ext i; fin_cases i <;> simp
          map_add' := fun q1 q2 => by ext i; fin_cases i <;> simp
          map_smul' := fun c q => by ext i; fin_cases i <;> simp }
    have hd : |(drot p).det| = 4 / ((p.1 + 1) ^ 2 + p.2 ^ 2) ^ 2 := by
      change |(drot p).toLinearMap.det| = _
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      let a0 := 2 * ((p.1 + 1) ^ 2 - p.2 ^ 2) / ((p.1 + 1) ^ 2 + p.2 ^ 2) ^ 2
      let b0 := 4 * (p.1 + 1) * p.2 / ((p.1 + 1) ^ 2 + p.2 ^ 2) ^ 2
      have m00 : LinearMap.toMatrix b b (drot p).toLinearMap 0 0 = a0 := by
        simp [drot, a0, b, LinearMap.toMatrix_apply]
      have m10 : LinearMap.toMatrix b b (drot p).toLinearMap 1 0 = -b0 := by
        simp [drot, b0, b, LinearMap.toMatrix_apply]
      have m01 : LinearMap.toMatrix b b (drot p).toLinearMap 0 1 = b0 := by
        simp [drot, b0, b, LinearMap.toMatrix_apply]
      have m11 : LinearMap.toMatrix b b (drot p).toLinearMap 1 1 = a0 := by
        simp [drot, a0, b, LinearMap.toMatrix_apply]
      rw [m00, m01, m10, m11]
      have hv : a0 * a0 - b0 * -b0 = 4 / ((p.1 + 1) ^ 2 + p.2 ^ 2) ^ 2 := by
        dsimp [a0, b0]; field_simp; ring
      rw [hv, abs_of_pos (by positivity)]
    rw [hd]; dsimp only [hypRot]; field_simp; ring
  have hinj : InjOn hypRot A := fun p1 h1 p2 h2 heq => by
    have := congr_arg hypRotInv heq
    rwa [hypRot_left (hAp p1 h1), hypRot_left (hAp p2 h2)] at this
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAm
    (fun p hp => (hrotd p hp).hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hAm fun p hp => ?_
  rw [mul_comm (g (hypRot p)), ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), hdet p hp,
    mul_comm]

/-- **Schmidt's 2D hyperbolic isodiametric inequality (1948)**:
any measurable subset `E ⊆ ℍ²` with pairwise `hypDistSq p q ≤ 4 S²` (i.e. hyperbolic
diameter at most `2 arcsinh S`, `S ≥ 0`) has hyperbolic area at most
`2 π (√(1 + S²) - 1) = hypArea (hypDisk S)`. -/
theorem hyperbolic_isodiametric_2d {E : Set (ℝ × ℝ)} {S : ℝ}
    (hEm : MeasurableSet E) (hEsub : ∀ p ∈ E, 0 < p.2) (hS : 0 ≤ S)
    (hdiam : ∀ p ∈ E, ∀ q ∈ E, hypDistSq p q ≤ 4 * S ^ 2) :
    hypArea E ≤ ENNReal.ofReal (2 * π * (√(1 + S ^ 2) - 1)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  -- First reduce to nonempty compact `K0 ⊆ hypDisk B` where `B = 2 S √(1 + S²)` (radius `2 R`).
  let B : ℝ := 2 * S * √(1 + S ^ 2)
  have hB : 0 ≤ B := by positivity
  have hB_rad : 2 * (√(1 + B ^ 2) - 1) = 4 * S ^ 2 := by
    have : 1 + B ^ 2 = (1 + 2 * S ^ 2) ^ 2 := by
      dsimp [B]
      have h1 : √(1 + S ^ 2) ^ 2 = 1 + S ^ 2 := Real.sq_sqrt (by positivity)
      calc 1 + (2 * S * √(1 + S ^ 2)) ^ 2 = 1 + 4 * S ^ 2 * √(1 + S ^ 2) ^ 2 := by ring
        _ = 1 + 4 * S ^ 2 * (1 + S ^ 2) := by rw [h1]
        _ = (1 + 2 * S ^ 2) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]; ring
  let X : Set (ℝ × ℝ) := hypDisk B
  have hXc : IsCompact X := by
    let CB := √(1 + B ^ 2)
    have hCB1 : 1 ≤ CB := by
      exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    have hcl : IsClosed X := by
      have heq : X = {p : ℝ × ℝ | (CB + B)⁻¹ ≤ p.2 ∧
          p.1 ^ 2 + (p.2 - 1) ^ 2 ≤ 2 * (CB - 1) * p.2} := by
        ext ⟨x, y⟩
        change (0 < y ∧ ((x - 0) ^ 2 + (y - 1) ^ 2) / (y * 1) ≤ 2 * (CB - 1)) ↔ _
        constructor
        · rintro ⟨hy, hle⟩
          have h1 := (div_le_iff₀ (by linarith : 0 < y * 1)).mp hle
          have hCB_sq : CB ^ 2 = 1 + B ^ 2 := Real.sq_sqrt (by positivity)
          have hpos : 0 < CB + B := by linarith
          refine ⟨(inv_le_iff_one_le_mul₀' hpos).mpr ?_, by linarith⟩
          have hge : CB - B ≤ y := by
            by_contra hlt
            have : 0 < (y - (CB - B)) * (y - (CB + B)) :=
              mul_pos_of_neg_of_neg (by linarith)
                (by nlinarith [sq_nonneg x, sq_nonneg (y - CB)])
            nlinarith [sq_nonneg x]
          calc (1 : ℝ) = (CB + B) * (CB - B) := by nlinarith
            _ ≤ (CB + B) * y := mul_le_mul_of_nonneg_left hge hpos.le
        · rintro ⟨hylo, hle⟩
          have hy : 0 < y := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hylo
          exact ⟨hy, (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
      rw [heq]
      exact (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 ^ 2 + (p.2 - 1) ^ 2)
          (by fun_prop : Continuous fun p : ℝ × ℝ => 2 * (CB - 1) * p.2))
    refine Metric.isCompact_of_isClosed_isBounded hcl
      (isBounded_iff_forall_norm_le.mpr ⟨CB + B, fun ⟨x, y⟩ ⟨hy, hle⟩ => ?_⟩)
    have h1 := (div_le_iff₀ (by linarith : 0 < y * 1)).mp hle
    have hCB_sq : CB ^ 2 = 1 + B ^ 2 := Real.sq_sqrt (by positivity)
    have hyhi : y ≤ CB + B := by nlinarith [sq_nonneg x, sq_nonneg (y - CB)]
    have hxhi : |x| ≤ CB + B := by
      have hsq : x ^ 2 ≤ (CB + B) ^ 2 := by nlinarith
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by linarith : 0 ≤ CB + B)]
      exact Real.sqrt_le_sqrt hsq
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy]
    exact max_le hxhi hyhi
  have hXarea_fin : hypArea X ≠ ⊤ := by
    rw [hypArea_disk hB]; exact ENNReal.ofReal_ne_top
  -- Admissible compact family `Adm = {K ⊆ X : IsCompact K, K.Nonempty, diam ≤ 2R}`.
  let Adm : Set (Set (ℝ × ℝ)) :=
    {K | IsCompact K ∧ K.Nonempty ∧ K ⊆ X ∧ ∀ p ∈ K, ∀ q ∈ K, hypDistSq p q ≤ 4 * S ^ 2}
  have hAdm_ne : Adm.Nonempty :=
    ⟨{(0, 1)}, isCompact_singleton, singleton_nonempty _,
      singleton_subset_iff.mpr ⟨zero_lt_one, by unfold hypDistSq; norm_num; positivity⟩,
      by rintro _ rfl _ rfl; unfold hypDistSq; norm_num; positivity⟩
  have hAdm_bdd : BddAbove (range fun K : Adm => (hypArea K.1).toReal) :=
    ⟨(hypArea X).toReal, by
      rintro _ ⟨K, rfl⟩
      exact ENNReal.toReal_mono hXarea_fin (lintegral_mono_set K.2.2.2.1)⟩
  -- Continuity properties along a Hausdorff-convergent sequence in `X`.
  have harea_usc : ∀ (K : ℕ → Set (ℝ × ℝ)) (K0 : Set (ℝ × ℝ)),
      IsCompact K0 → K0 ⊆ X → (∀ n, K n ⊆ X) →
      (∀ ε > 0, ∀ᶠ n in atTop, K n ⊆ Metric.thickening ε K0) →
      ∀ α : ℝ, (∀ n, α ≤ (hypArea (K n)).toReal) → α ≤ (hypArea K0).toReal := by
    intro K K0 hK0c hK0X hKX hth α hα
    have hdec : Antitone (fun k : ℕ => X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0) :=
      fun j k hjk => inter_subset_inter_right X (Metric.thickening_mono
        (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)) K0)
    have hinter : (⋂ k : ℕ, X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0) = K0 := by
      ext p; simp only [mem_iInter, mem_inter_iff]
      constructor
      · intro h
        rw [← hK0c.isClosed.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
        have hlt : ((k : ℝ) + 1)⁻¹ < ε := (inv_lt_comm₀ (by positivity) hε).mpr (by linarith)
        obtain ⟨q, hq, hpq⟩ := Metric.mem_thickening_iff.mp (h k).2
        exact ⟨q, hq, hpq.trans hlt⟩
      · exact fun hp k =>
          ⟨hK0X hp, Metric.mem_thickening_iff.mpr ⟨p, hp, by rw [dist_self]; positivity⟩⟩
    have htend : Tendsto (fun k : ℕ => hypArea (X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0))
        atTop (𝓝 (hypArea K0)) := by
      let μh0 : Measure (ℝ × ℝ) := volume.withDensity fun p => ENNReal.ofReal ((p.2 ^ 2)⁻¹)
      have hμ0 : ∀ A : Set (ℝ × ℝ), MeasurableSet A → hypArea A = μh0 A :=
        fun A hAm => (withDensity_apply _ hAm).symm
      have h1 : Tendsto (fun k : ℕ => μh0 (X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0))
          atTop (𝓝 (μh0 (⋂ k : ℕ, X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0))) :=
        tendsto_measure_iInter_atTop
          (fun k => (hXc.isClosed.measurableSet.inter
            Metric.isOpen_thickening.measurableSet).nullMeasurableSet)
          hdec ⟨0,
            by rw [← hμ0 _ (hXc.isClosed.measurableSet.inter
              Metric.isOpen_thickening.measurableSet)];
                exact ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set inter_subset_left)⟩
      have h2 : Tendsto (fun k : ℕ => hypArea (X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0))
          atTop (𝓝 (μh0 (⋂ k : ℕ, X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0))) :=
        h1.congr fun k =>
          (hμ0 _ (hXc.isClosed.measurableSet.inter Metric.isOpen_thickening.measurableSet)).symm
      rw [hinter, ← hμ0 K0 hK0c.isClosed.measurableSet] at h2; exact h2
    have hge : ∀ k : ℕ, α ≤ (hypArea (X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0)).toReal := by
      intro k
      obtain ⟨n, hn⟩ := (hth (((k : ℝ) + 1)⁻¹) (by positivity)).exists
      exact (hα n).trans (ENNReal.toReal_mono
        (ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set inter_subset_left))
        (lintegral_mono_set (subset_inter (hKX n) hn)))
    exact ge_of_tendsto ((ENNReal.tendsto_toReal
      (ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set hK0X))).comp htend)
      (Filter.Eventually.of_forall fun k => hge k)
  have hdiam_lim : ∀ (K : ℕ → Set (ℝ × ℝ)) (K0 : Set (ℝ × ℝ)),
      (∀ n, (K n).Nonempty) → (∀ n, ∀ p ∈ K n, ∀ q ∈ K n, hypDistSq p q ≤ 4 * S ^ 2) →
      (∀ ε > 0, ∀ᶠ n in atTop, K0 ⊆ Metric.thickening ε (K n)) →
      K0 ⊆ X → ∀ p ∈ K0, ∀ q ∈ K0, hypDistSq p q ≤ 4 * S ^ 2 := by
    intro K K0 _ hd hth hK0X p hp q hq
    have hseq_pq : ∀ k : ℕ, ∃ pn qn : ℝ × ℝ,
        dist p pn < ((k : ℝ) + 1)⁻¹ ∧ dist q qn < ((k : ℝ) + 1)⁻¹ ∧
        hypDistSq pn qn ≤ 4 * S ^ 2 := by
      intro k
      obtain ⟨n, hn⟩ := (hth (((k : ℝ) + 1)⁻¹) (by positivity)).exists
      obtain ⟨pn, hpn, hdp⟩ := Metric.mem_thickening_iff.mp (hn hp)
      obtain ⟨qn, hqn, hdq⟩ := Metric.mem_thickening_iff.mp (hn hq)
      exact ⟨pn, qn, hdp, hdq, hd n pn hpn qn hqn⟩
    choose pn qn hdp hdq hdn using hseq_pq
    have hinv0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpt : Tendsto pn atTop (𝓝 p) := Metric.tendsto_nhds.mpr fun ε hε => by
      filter_upwards [hinv0.eventually (gt_mem_nhds hε)] with k hk
      rw [dist_comm]; exact (hdp k).trans hk
    have hqt : Tendsto qn atTop (𝓝 q) := Metric.tendsto_nhds.mpr fun ε hε => by
      filter_upwards [hinv0.eventually (gt_mem_nhds hε)] with k hk
      rw [dist_comm]; exact (hdq k).trans hk
    have hcont_d : ContinuousAt (fun r : (ℝ × ℝ) × (ℝ × ℝ) => hypDistSq r.1 r.2) (p, q) := by
      dsimp [hypDistSq]
      exact ContinuousAt.div (by fun_prop) (by fun_prop)
        (mul_pos (hK0X hp).1 (hK0X hq).1).ne'
    exact le_of_tendsto (hcont_d.tendsto.comp (hpt.prodMk_nhds hqt)) (Eventually.of_forall hdn)
  -- Step 1: Existence of an area maximizer in `Adm`.
  let Amax : ℝ := ⨆ K : Adm, (hypArea K.1).toReal
  have hex_max : ∃ K : Set (ℝ × ℝ), K ∈ Adm ∧ (hypArea K).toReal = Amax := by
    have : Nonempty Adm := hAdm_ne.to_subtype
    have hseq : ∀ n : ℕ, ∃ K : Adm, Amax - ((n : ℝ) + 1)⁻¹ < (hypArea K.1).toReal := fun n =>
      exists_lt_of_lt_ciSup (by linarith [show 0 < ((n : ℝ) + 1)⁻¹ by positivity])
    choose Kn hKn using hseq
    obtain ⟨K0, φ, hφ, hK0c, hK0ne, hK0X, hth⟩ := blaschke_subseq_2d hXc
      (fun n => (Kn n).1) (fun n => (Kn n).2.1) (fun n => (Kn n).2.2.1) (fun n => (Kn n).2.2.2.1)
    have hK0adm : K0 ∈ Adm := ⟨hK0c, hK0ne, hK0X,
      hdiam_lim (fun n => (Kn (φ n)).1) K0 (fun n => (Kn (φ n)).2.2.1)
        (fun n => (Kn (φ n)).2.2.2.2) (fun ε hε => (hth ε hε).mono fun _ h => h.2) hK0X⟩
    refine ⟨K0, hK0adm, le_antisymm (le_ciSup hAdm_bdd ⟨K0, hK0adm⟩) ?_⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    have hlt : ((N : ℝ) + 1)⁻¹ < ε := by
      rw [inv_lt_comm₀ (by positivity) hε]; linarith
    have hge := harea_usc (fun k => (Kn (φ (k + N))).1) K0 hK0c hK0X
      (fun k => (Kn (φ (k + N))).2.2.2.1)
      (fun δ hδ => ((tendsto_add_atTop_nat N).eventually (hth δ hδ)).mono fun _ h => h.1)
      (Amax - ε) fun k => by
        have h1 : ((φ (k + N) : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity)
            (by exact_mod_cast Nat.add_le_add_right ((Nat.le_add_left N k).trans (hφ.id_le _)) 1)
        linarith [hKn (φ (k + N))]
    linarith
  -- Step 2: Among area maximizers in `Adm`, minimize `J(K) = ∫_K hypDistSq p (0, 1) / p.2^2`.
  let J : Set (ℝ × ℝ) → ℝ := fun K => ∫ p in K, hypDistSq p (0, 1) / p.2 ^ 2
  let MaxSet : Set (Set (ℝ × ℝ)) := {K ∈ Adm | (hypArea K).toReal = Amax}
  obtain ⟨Km0, hKm0a, hKm0v⟩ := hex_max
  have hMax_ne : MaxSet.Nonempty := ⟨Km0, hKm0a, hKm0v⟩
  have hJ_nonneg : ∀ K ∈ MaxSet, 0 ≤ J K := fun K hK =>
    setIntegral_nonneg hK.1.1.isClosed.measurableSet fun p hp => by
      have hy := (hK.1.2.2.1 hp).1; dsimp [hypDistSq]; positivity
  have hJ_bdd : BddBelow (range fun K : MaxSet => J K.1) :=
    ⟨0, by rintro _ ⟨K, rfl⟩; exact hJ_nonneg K.1 K.2⟩
  let Jmin : ℝ := ⨅ K : MaxSet, J K.1
  obtain ⟨Kstar, hKstar_max, hKstar_J⟩ : ∃ K ∈ MaxSet, J K = Jmin := by
    have : Nonempty MaxSet := hMax_ne.to_subtype
    have hseq : ∀ n : ℕ, ∃ K : MaxSet, J K.1 < Jmin + ((n : ℝ) + 1)⁻¹ := fun n =>
      exists_lt_of_ciInf_lt (by linarith [show 0 < ((n : ℝ) + 1)⁻¹ by positivity])
    choose Kn hKn using hseq
    obtain ⟨K0, φ, hφ, hK0c, hK0ne, hK0X, hth⟩ := blaschke_subseq_2d hXc
      (fun n => (Kn n).1) (fun n => (Kn n).2.1.1) (fun n => (Kn n).2.1.2.1)
      (fun n => (Kn n).2.1.2.2.1)
    have hK0adm : K0 ∈ Adm := ⟨hK0c, hK0ne, hK0X,
      hdiam_lim (fun n => (Kn (φ n)).1) K0 (fun n => (Kn (φ n)).2.1.2.1)
        (fun n => (Kn (φ n)).2.1.2.2.2) (fun ε hε => (hth ε hε).mono fun _ h => h.2) hK0X⟩
    have hK0area : (hypArea K0).toReal = Amax :=
      le_antisymm (le_ciSup hAdm_bdd ⟨K0, hK0adm⟩)
        (harea_usc (fun n => (Kn (φ n)).1) K0 hK0c hK0X (fun n => (Kn (φ n)).2.1.2.2.1)
          (fun ε hε => (hth ε hε).mono fun _ h => h.1) Amax
          fun n => (Kn (φ n)).2.2.symm.le)
    have hK0max : K0 ∈ MaxSet := ⟨hK0adm, hK0area⟩
    -- Show `J (Kn (φ n)) → J K0` since `hypArea (Kn (φ n) \ K0) → 0` and areas equal `Amax`.
    have hJ_le : J K0 ≤ Jmin := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let CB := √(1 + B ^ 2)
      let W : ℝ := 2 * (CB - 1) + 1
      have hW_pos : 0 < W := by
        have : 1 ≤ CB := by exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
        linarith
      have hw_bound : ∀ p ∈ X, 0 ≤ hypDistSq p (0, 1) ∧ hypDistSq p (0, 1) ≤ W := by
        intro p hp
        refine ⟨by have := hp.1; dsimp [hypDistSq]; positivity, ?_⟩
        have := hp.2; dsimp [W, CB] at this ⊢; linarith
      -- Since `⋂_k (X ∩ thickening (1/(k+1)) K0) = K0`, pick `k` with excess `hypArea < ε/(4W)`.
      have hdec : Antitone (fun k : ℕ => X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0) :=
        fun j k hjk => inter_subset_inter_right X (Metric.thickening_mono
          (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)) K0)
      have hinter : (⋂ k : ℕ, X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0) = K0 := by
        ext p; simp only [mem_iInter, mem_inter_iff]
        refine ⟨fun h => ?_, fun hp k =>
          ⟨hK0X hp, Metric.mem_thickening_iff.mpr ⟨p, hp, by rw [dist_self]; positivity⟩⟩⟩
        rw [← hK0c.isClosed.closure_eq, Metric.mem_closure_iff]; intro δ hδ
        obtain ⟨k, hk⟩ := exists_nat_gt δ⁻¹
        obtain ⟨q, hq, hpq⟩ := Metric.mem_thickening_iff.mp (h k).2
        exact ⟨q, hq, hpq.trans ((inv_lt_comm₀ (by positivity) hδ).mpr (by linarith))⟩
      let μh : Measure (ℝ × ℝ) := volume.withDensity fun p => ENNReal.ofReal ((p.2 ^ 2)⁻¹)
      have hμh_eq : ∀ A : Set (ℝ × ℝ), MeasurableSet A → μh A = hypArea A := fun A hAm =>
        withDensity_apply _ hAm
      have htend : Tendsto (fun k : ℕ => (μh (X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0)).toReal)
          atTop (𝓝 (μh K0).toReal) := by
        have hfin0 : μh K0 ≠ ⊤ := by
          rw [hμh_eq K0 hK0c.isClosed.measurableSet]
          exact ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set hK0X)
        have hfin1 : μh (X ∩ Metric.thickening (((0 : ℕ) : ℝ) + 1)⁻¹ K0) ≠ ⊤ := by
          rw [hμh_eq _ (hXc.isClosed.measurableSet.inter Metric.isOpen_thickening.measurableSet)]
          exact ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set inter_subset_left)
        have h1 : Tendsto (fun k : ℕ => μh (X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0))
            atTop (𝓝 (μh K0)) := by
          have h2 : Tendsto (fun k : ℕ => μh (X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0))
              atTop (𝓝 (μh (⋂ k : ℕ, X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0))) :=
            tendsto_measure_iInter_atTop
              (fun k => (hXc.isClosed.measurableSet.inter
                Metric.isOpen_thickening.measurableSet).nullMeasurableSet) hdec ⟨0, hfin1⟩
          rwa [hinter] at h2
        exact (ENNReal.tendsto_toReal hfin0).comp h1
      obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp htend) (ε / (4 * W)) (by positivity)
      have hk' := hk k le_rfl
      rw [Real.dist_eq, hμh_eq K0 hK0c.isClosed.measurableSet, hK0area] at hk'
      obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (hth (((k : ℝ) + 1)⁻¹) (by positivity))
      obtain ⟨N2, hN2⟩ := exists_nat_gt (2 / ε)
      let n := max N1 N2
      let A := (Kn (φ n)).1
      have hAc : IsCompact A := (Kn (φ n)).2.1.1
      have hAm : MeasurableSet A := hAc.isClosed.measurableSet
      have hK0m : MeasurableSet K0 := hK0c.isClosed.measurableSet
      have hAX : A ⊆ X := (Kn (φ n)).2.1.2.2.1
      have hAsub : A ⊆ X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0 :=
        subset_inter hAX (hN1 n (le_max_left _ _)).1
      have hdiff1 : (μh (A \ K0)).toReal ≤ ε / (4 * W) := by
        let Uk := X ∩ Metric.thickening (((k : ℝ) + 1)⁻¹) K0
        have hUkm : MeasurableSet Uk :=
          hXc.isClosed.measurableSet.inter Metric.isOpen_thickening.measurableSet
        have hle : μh (A \ K0) ≤ μh (Uk \ K0) := measure_mono (sdiff_subset_sdiff_left hAsub)
        have hUkfin : μh Uk ≠ ⊤ := by
          rw [hμh_eq Uk hUkm]; exact ne_top_of_le_ne_top hXarea_fin
            (lintegral_mono_set inter_subset_left)
        have hK0Uk : K0 ⊆ Uk := fun x hx => ⟨hK0X hx,
          Metric.mem_thickening_iff.mpr ⟨x, hx, by rw [dist_self]; positivity⟩⟩
        have hadd : μh (Uk \ K0) + μh K0 = μh Uk := by
          have := measure_inter_add_sdiff (μ := μh) Uk hK0m
          rwa [inter_eq_self_of_subset_right hK0Uk, add_comm] at this
        have htr : (μh (Uk \ K0)).toReal = (μh Uk).toReal - Amax := by
          have := congr_arg ENNReal.toReal hadd
          rw [ENNReal.toReal_add (ne_top_of_le_ne_top hUkfin (measure_mono sdiff_subset))
            (ne_top_of_le_ne_top hUkfin (measure_mono hK0Uk)),
            hμh_eq K0 hK0m, hK0area] at this
          linarith
        exact (ENNReal.toReal_mono (ne_top_of_le_ne_top hUkfin (measure_mono sdiff_subset))
          hle).trans
          (by rw [htr]; linarith [abs_lt.mp hk'])
      have hdiff2 : (μh (K0 \ A)).toReal = (μh (A \ K0)).toReal := by
        have h1 := measure_inter_add_sdiff (μ := μh) A hK0m
        have h2 := measure_inter_add_sdiff (μ := μh) K0 hAm
        have heq_m : μh A = μh K0 := by
          have hfa : hypArea A ≠ ⊤ := ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set hAX)
          have hf0 : hypArea K0 ≠ ⊤ := ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set hK0X)
          rw [hμh_eq A hAm, hμh_eq K0 hK0m, ← ENNReal.ofReal_toReal hfa,
            ← ENNReal.ofReal_toReal hf0, (Kn (φ n)).2.2, hK0area]
        rw [inter_comm K0 A, ← heq_m] at h2
        have hfin : μh (A ∩ K0) ≠ ⊤ := by
          rw [hμh_eq _ (hAm.inter hK0m)]
          exact ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set (inter_subset_left.trans hAX))
        exact congr_arg ENNReal.toReal ((ENNReal.add_right_inj hfin).mp (h2.trans h1.symm))
      have hint_J : ∀ C : Set (ℝ × ℝ), IsCompact C → C ⊆ X →
          IntegrableOn (fun p : ℝ × ℝ => hypDistSq p (0, 1) / p.2 ^ 2) C := fun C hCc hCX =>
        (ContinuousOn.div (ContinuousOn.div (by fun_prop) (by fun_prop)
          fun p hp => (mul_pos (hCX hp).1 zero_lt_one).ne') (by fun_prop)
          fun p hp => pow_ne_zero 2 (hCX hp).1.ne').integrableOn_compact hCc
      have hJK0 : J K0 - J A ≤ ∫ p in K0 \ A, hypDistSq p (0, 1) / p.2 ^ 2 := by
        have s1 := (integral_inter_add_sdiff hAm (hint_J K0 hK0c hK0X)).symm
        have s2 := (integral_inter_add_sdiff hK0m (hint_J A hAc hAX)).symm
        rw [inter_comm A K0] at s2
        have hnn : 0 ≤ ∫ p in A \ K0, hypDistSq p (0, 1) / p.2 ^ 2 :=
          setIntegral_nonneg (hAm.diff hK0m) fun p hp =>
            div_nonneg (hw_bound p (hAX hp.1)).1 (sq_nonneg _)
        change (∫ p in K0, _) - (∫ p in A, _) ≤ _
        linarith
      have hup : ∫ p in K0 \ A, hypDistSq p (0, 1) / p.2 ^ 2 ≤ W * (μh (K0 \ A)).toReal := by
        have hle_int : ∫ p in K0 \ A, hypDistSq p (0, 1) / p.2 ^ 2 ≤
            ∫ p in K0 \ A, W * (p.2 ^ 2)⁻¹ :=
          setIntegral_mono_on ((hint_J K0 hK0c hK0X).mono_set sdiff_subset)
            (((continuousOn_const.mul ((continuous_snd.pow 2).continuousOn.inv₀
              fun p hp => pow_ne_zero 2 (hK0X hp).1.ne')).integrableOn_compact hK0c).mono_set
              sdiff_subset) (hK0m.diff hAm) fun p hp => by
                rw [div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_right (hw_bound p (hK0X hp.1)).2 (by positivity)
        have hrhs : ∫ p in K0 \ A, W * (p.2 ^ 2)⁻¹ = W * (μh (K0 \ A)).toReal := by
          have hinv_int : IntegrableOn (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹) (K0 \ A) :=
            (((continuous_snd.pow 2).continuousOn.inv₀ fun p hp =>
              pow_ne_zero 2 (hK0X hp).1.ne').integrableOn_compact hK0c).mono_set sdiff_subset
          have hinv_nn : 0 ≤ᵐ[volume.restrict (K0 \ A)] fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹ :=
            ae_restrict_of_forall_mem (hK0m.diff hAm) fun p _ => inv_nonneg.mpr (sq_nonneg _)
          rw [integral_const_mul, hμh_eq _ (hK0m.diff hAm), hypArea,
            ← ofReal_integral_eq_lintegral_ofReal hinv_int hinv_nn,
            ENNReal.toReal_ofReal (setIntegral_nonneg (hK0m.diff hAm) fun p _ =>
              inv_nonneg.mpr (sq_nonneg _))]
        exact hle_int.trans_eq hrhs
      have hJA : J A < Jmin + ε / 2 := by
        have h1 : J A < Jmin + ((φ n : ℝ) + 1)⁻¹ := hKn (φ n)
        have h2 : ((φ n : ℝ) + 1)⁻¹ < ε / 2 := by
          rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
          have hfn : (N2 : ℝ) ≤ (φ n : ℝ) :=
            Nat.cast_le.mpr ((le_max_right N1 N2).trans (hφ.id_le n))
          have := (div_lt_iff₀ hε).mp hN2
          nlinarith
        linarith
      have hprod : W * (μh (K0 \ A)).toReal ≤ ε / 4 := by
        rw [hdiff2]
        calc W * (μh (A \ K0)).toReal ≤ W * (ε / (4 * W)) :=
              mul_le_mul_of_nonneg_left hdiff1 hW_pos.le
          _ = ε / 4 := by field_simp
      linarith
    exact ⟨K0, hK0max, le_antisymm hJ_le (ciInf_le hJ_bdd ⟨K0, hK0max⟩)⟩
  -- Step 3: `horoSteiner` preserves `J`'s `y`-part and decreases `x² / y³`, so `Kstar` is
  -- a.e.-invariant under `reflX` and under its 90-degree-rotated conjugate; composing gives `invI`.
  have hJ_sym : ∀ K ∈ MaxSet, hypArea (K \ (fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' K) = 0 ∨
      J (horoSteiner K) < J K := by
    intro K ⟨⟨hKc, hKne, hKX, hKd⟩, hKa⟩
    obtain ⟨hSc, hSX, hSd, hSa, hmom_le, hmom_eq⟩ := horoSteiner_props hKc hS hB hKX hKd
    have hsplit : ∀ C : Set (ℝ × ℝ), IsCompact C → C ⊆ X →
        J C = (∫ p in C, p.1 ^ 2 / p.2 ^ 3) + ∫ p in C, (p.2 - 1) ^ 2 / p.2 ^ 3 := by
      intro C hCc hCX
      have h1 : IntegrableOn (fun p : ℝ × ℝ => p.1 ^ 2 / p.2 ^ 3) C :=
        (ContinuousOn.div (by fun_prop) (by fun_prop)
          fun p hp => pow_ne_zero 3 (hCX hp).1.ne').integrableOn_compact hCc
      have h2 : IntegrableOn (fun p : ℝ × ℝ => (p.2 - 1) ^ 2 / p.2 ^ 3) C :=
        (ContinuousOn.div (by fun_prop) (by fun_prop)
          fun p hp => pow_ne_zero 3 (hCX hp).1.ne').integrableOn_compact hCc
      rw [← integral_add h1 h2]
      refine setIntegral_congr_fun hCc.isClosed.measurableSet fun p hp => ?_
      have hy : p.2 ≠ 0 := (hCX hp).1.ne'
      dsimp [hypDistSq]; field_simp; ring
    have hypart : ∫ p in horoSteiner K, (p.2 - 1) ^ 2 / p.2 ^ 3 =
        ∫ p in K, (p.2 - 1) ^ 2 / p.2 ^ 3 := by
      have hcalc : ∀ C : Set (ℝ × ℝ), IsCompact C → C ⊆ X →
          ∫ p in C, (p.2 - 1) ^ 2 / p.2 ^ 3 =
            ∫ y : ℝ, (if 0 < y then ((y - 1) ^ 2 / y ^ 3) *
              (volume {x : ℝ | (x, y) ∈ C}).toReal else 0) := by
        intro C hCc hCX
        have hi : Integrable (C.indicator fun p : ℝ × ℝ => (p.2 - 1) ^ 2 / p.2 ^ 3) :=
          ((ContinuousOn.div (by fun_prop) (by fun_prop)
            fun p hp => pow_ne_zero 3 (hCX hp).1.ne').integrableOn_compact hCc).integrable_indicator
            hCc.isClosed.measurableSet
        rw [← integral_indicator hCc.isClosed.measurableSet, Measure.volume_eq_prod,
          integral_prod_symm _ hi]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only; by_cases hy : 0 < y
        · rw [if_pos hy]
          have hind : (fun x : ℝ => C.indicator (fun p : ℝ × ℝ => (p.2 - 1) ^ 2 / p.2 ^ 3) (x, y)) =
              {x : ℝ | (x, y) ∈ C}.indicator (fun _ => (y - 1) ^ 2 / y ^ 3) := by
            ext x; by_cases hx : (x, y) ∈ C
            · have hx' : x ∈ {x : ℝ | (x, y) ∈ C} := hx
              simp [indicator_of_mem hx, indicator_of_mem hx']
            · have hx' : x ∉ {x : ℝ | (x, y) ∈ C} := hx
              simp [indicator_of_notMem hx, indicator_of_notMem hx']
          simp only [hind]
          have hSm : MeasurableSet {x : ℝ | (x, y) ∈ C} :=
            hCc.isClosed.measurableSet.preimage (measurable_id.prodMk measurable_const)
          rw [integral_indicator hSm, setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
        · rw [if_neg hy]
          have : (fun x : ℝ => C.indicator (fun p : ℝ × ℝ => (p.2 - 1) ^ 2 / p.2 ^ 3) (x, y)) =
              fun _ => 0 := by
            ext x; exact indicator_of_notMem (show (x, y) ∉ C from fun hx => hy (hCX hx).1) _
          simp [this]
      rw [hcalc _ hSc hSX, hcalc _ hKc hKX]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only; by_cases hy : 0 < y
      · rw [if_pos hy, if_pos hy]; congr 2
        by_cases hne : ∃ x, (x, y) ∈ K
        · have heq : {x : ℝ | (x, y) ∈ horoSteiner K} =
              Icc (-((volume {x : ℝ | (x, y) ∈ K}).toReal / 2))
                ((volume {x : ℝ | (x, y) ∈ K}).toReal / 2) := by
            ext u; change ((∃ x, (x, y) ∈ K) ∧ |u| ≤ _) ↔ _; simp [hne, abs_le]
          have hfin : volume {x : ℝ | (x, y) ∈ K} ≠ ⊤ := by
            obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
            refine ((measure_mono (t := Icc (-R) R) fun x hx => abs_le.mp ?_).trans_lt
              (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
            have := hR (x, y) hx; rw [Prod.norm_def] at this; exact (le_max_left _ _).trans this
          simp only [heq, Real.volume_Icc]; rw [show (volume {x : ℝ | (x, y) ∈ K}).toReal / 2 -
              -((volume {x : ℝ | (x, y) ∈ K}).toReal / 2) =
              (volume {x : ℝ | (x, y) ∈ K}).toReal by ring,
            ENNReal.ofReal_toReal hfin]
        · have h1 : {x : ℝ | (x, y) ∈ horoSteiner K} = ∅ := by
            ext u; change ((∃ x, (x, y) ∈ K) ∧ _) ↔ False; simp [hne]
          have h2 : {x : ℝ | (x, y) ∈ K} = ∅ := by
            ext x; change (x, y) ∈ K ↔ False; exact ⟨fun h => hne ⟨x, h⟩, False.elim⟩
          simp [h1, h2]
      · simp [hy]
    rcases eq_or_lt_of_le hmom_le with heq | hlt
    · exact Or.inl (hmom_eq heq)
    · right; rw [hsplit _ hSc hSX, hsplit _ hKc hKX, hypart]; linarith
  have hKstar_sym1 : hypArea (Kstar \ (fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' Kstar) = 0 := by
    clear hXc harea_usc hdiam_lim; rcases hJ_sym Kstar hKstar_max with h0 | hlt
    · exact h0
    · exfalso
      obtain ⟨⟨hKc, ⟨p0, hp0⟩, hKX, hKd⟩, hKa⟩ := hKstar_max
      obtain ⟨hSc, hSX, hSd, hSa, -, -⟩ := horoSteiner_props hKc hS hB hKX hKd
      have hSne : (horoSteiner Kstar).Nonempty := ⟨(0, p0.2),
        ⟨p0.1, hp0⟩, by rw [abs_zero]; positivity⟩
      have hSmax : horoSteiner Kstar ∈ MaxSet := ⟨⟨hSc, hSne, hSX, hSd⟩, by rw [hSa, hKa]⟩
      have := ciInf_le hJ_bdd ⟨horoSteiner Kstar, hSmax⟩
      linarith
  let rot := hypRot
  let rotInv := hypRotInv
  have hrot_pos : ∀ p : ℝ × ℝ, 0 < p.2 → 0 < (rot p).2 := fun p hp =>
    div_pos (by linarith) (by positivity)
  have hrot_left : ∀ p : ℝ × ℝ, 0 < p.2 → rotInv (rot p) = p := fun _ hp => hypRot_left hp
  have hrot_right : ∀ q : ℝ × ℝ, 0 < q.2 → rot (rotInv q) = q := fun _ hq => hypRot_right hq
  have hrot_dist : ∀ p q : ℝ × ℝ, 0 < p.2 → 0 < q.2 →
      hypDistSq (rot p) (rot q) = hypDistSq p q := fun p q hp hq => by
    have hdp : (p.1 + 1) ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
    have hdq : (q.1 + 1) ^ 2 + q.2 ^ 2 ≠ 0 := by positivity
    have hp2 : p.2 ≠ 0 := hp.ne'; have hq2 : q.2 ≠ 0 := hq.ne'
    dsimp [hypDistSq, rot, hypRot]; field_simp; ring
  have hrot_i : rot (0, 1) = (0, 1) := by ext <;> (simp [rot, hypRot]; try norm_num)
  have hrot_area := hypRot_lintegral
  -- Check `rot '' Kstar ∈ MaxSet` with `J (rot '' Kstar) = J Kstar = Jmin`.
  let RK : Set (ℝ × ℝ) := rot '' Kstar
  have hRK_max : RK ∈ MaxSet ∧ J RK = Jmin := by
    clear hXc harea_usc hdiam_lim; have ⟨⟨hKc, hKne, hKX, hKd⟩, hKa⟩ := hKstar_max
    have hrot_cont : ContinuousOn rot Kstar :=
      (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun p hp => by have := (hKX hp).1; positivity).prodMk
      (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun p hp => by have := (hKX hp).1; positivity)
    have hRKc : IsCompact RK := hKc.image_of_continuousOn hrot_cont
    have hRKX : RK ⊆ X := by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨hrot_pos p (hKX hp).1, ?_⟩
      rw [← hrot_i, hrot_dist p (0, 1) (hKX hp).1 zero_lt_one]
      exact (hKX hp).2
    have hRKd : ∀ p ∈ RK, ∀ q ∈ RK, hypDistSq p q ≤ 4 * S ^ 2 := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      rw [hrot_dist p q (hKX hp).1 (hKX hq).1]; exact hKd p hp q hq
    have hRKa : hypArea RK = hypArea Kstar := by
      simpa [hypArea] using hrot_area Kstar (fun _ => 1) hKc.isClosed.measurableSet
        fun p hp => (hKX hp).1
    have hRKJ : J RK = J Kstar := by
      have hnn : ∀ C : Set (ℝ × ℝ), IsCompact C → C ⊆ X →
          ENNReal.ofReal (J C) =
            ∫⁻ q in C, ENNReal.ofReal (hypDistSq q (0, 1)) * ENNReal.ofReal ((q.2 ^ 2)⁻¹) := by
        intro C hCc hCX
        have hi : IntegrableOn (fun q : ℝ × ℝ => hypDistSq q (0, 1) / q.2 ^ 2) C :=
          (ContinuousOn.div (ContinuousOn.div (by fun_prop) (by fun_prop)
            fun q hq => (mul_pos (hCX hq).1 zero_lt_one).ne') (by fun_prop)
            fun q hq => pow_ne_zero 2 (hCX hq).1.ne').integrableOn_compact hCc
        rw [ofReal_integral_eq_lintegral_ofReal hi
          (ae_restrict_of_forall_mem hCc.isClosed.measurableSet fun q hq => by
            have := (hCX hq).1; dsimp [hypDistSq]; positivity)]
        refine setLIntegral_congr_fun hCc.isClosed.measurableSet fun q hq => ?_
        have h0 : 0 ≤ hypDistSq q (0, 1) := by have := (hCX hq).1; dsimp [hypDistSq]; positivity
        rw [div_eq_mul_inv, ENNReal.ofReal_mul h0]
      have heq_en : ENNReal.ofReal (J RK) = ENNReal.ofReal (J Kstar) := by
        rw [hnn RK hRKc hRKX, hnn Kstar hKc hKX,
          hrot_area Kstar (fun q => ENNReal.ofReal (hypDistSq q (0, 1)))
            hKc.isClosed.measurableSet (fun p hp => (hKX hp).1)]
        refine setLIntegral_congr_fun hKc.isClosed.measurableSet fun p hp => ?_
        have hd : hypDistSq (hypRot p) (0, 1) = hypDistSq p (0, 1) := by
          calc hypDistSq (hypRot p) (0, 1) = hypDistSq (rot p) (rot (0, 1)) := by rw [hrot_i]
            _ = hypDistSq p (0, 1) := hrot_dist p (0, 1) (hKX hp).1 zero_lt_one
        simp [hd]
      have h1 : 0 ≤ J RK := hJ_nonneg RK ⟨⟨hRKc, hKne.image rot, hRKX, hRKd⟩, by rw [hRKa, hKa]⟩
      have h2 : 0 ≤ J Kstar := hJ_nonneg Kstar hKstar_max
      rwa [ENNReal.ofReal_eq_ofReal_iff h1 h2] at heq_en
    exact ⟨⟨⟨hRKc, hKne.image rot, hRKX, hRKd⟩, by rw [hRKa, hKa]⟩, hRKJ.trans hKstar_J⟩
  have hRK_sym : hypArea (RK \ (fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' RK) = 0 := by
    clear hXc harea_usc hdiam_lim hJ_nonneg; rcases hJ_sym RK hRK_max.1 with h0 | hlt
    · exact h0
    · exfalso
      obtain ⟨⟨hKc, ⟨p0, hp0⟩, hKX, hKd⟩, hKa⟩ := hRK_max.1
      obtain ⟨hSc, hSX, hSd, hSa, -, -⟩ := horoSteiner_props hKc hS hB hKX hKd
      have hSne : (horoSteiner RK).Nonempty := ⟨(0, p0.2),
        ⟨p0.1, hp0⟩, by rw [abs_zero]; positivity⟩
      have := ciInf_le hJ_bdd ⟨horoSteiner RK, ⟨hSc, hSne, hSX, hSd⟩, by rw [hSa, hKa]⟩
      linarith [hRK_max.2]
  -- Pull back `hRK_sym` to circle inversion `reflC p = (p.1/(p.1²+p.2²), p.2/(p.1²+p.2²))`.
  let reflX : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, p.2)
  let reflC : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 / (p.1 ^ 2 + p.2 ^ 2), p.2 / (p.1 ^ 2 + p.2 ^ 2))
  let invI : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1 / (p.1 ^ 2 + p.2 ^ 2), p.2 / (p.1 ^ 2 + p.2 ^ 2))
  have hconj : ∀ p : ℝ × ℝ, 0 < p.2 → rotInv (reflX (rot p)) = reflC p := fun p hp => by
    have hd : (p.1 + 1) ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
    have hr : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
    have hsum : (1 - (-(rot p).1)) ^ 2 + (rot p).2 ^ 2 =
        4 * (p.1 ^ 2 + p.2 ^ 2) / ((p.1 + 1) ^ 2 + p.2 ^ 2) := by
      dsimp [rot, hypRot]; field_simp; ring
    ext <;> dsimp only [rotInv, hypRotInv, reflX, reflC] <;> rw [hsum] <;> dsimp only [rot,
      hypRot] <;>
      field_simp <;> ring
  have hKstar_sym2 : hypArea (Kstar \ reflC ⁻¹' Kstar) = 0 := by
    clear hXc harea_usc hdiam_lim hJ_bdd; have hKm := hKstar_max.1.1.isClosed.measurableSet
    have hKX := hKstar_max.1.2.2.1
    have hDm : MeasurableSet (Kstar \ reflC ⁻¹' Kstar) :=
      hKm.diff (hKm.preimage (by fun_prop))
    have himg : rot '' (Kstar \ reflC ⁻¹' Kstar) ⊆ RK \ reflX ⁻¹' RK := by
      rintro _ ⟨p, ⟨hp, hnp⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      rintro ⟨q, hq, heq⟩
      apply hnp
      have := congr_arg rotInv heq
      rw [hrot_left q (hKX hq).1, hconj p (hKX hp).1] at this
      change reflC p ∈ Kstar; rwa [← this]
    have heq_a : hypArea (Kstar \ reflC ⁻¹' Kstar) =
        hypArea (rot '' (Kstar \ reflC ⁻¹' Kstar)) := by
      symm
      simpa [hypArea] using hrot_area (Kstar \ reflC ⁻¹' Kstar) (fun _ => 1) hDm
        fun p hp => (hKX hp.1).1
    rw [heq_a]
    exact le_antisymm ((lintegral_mono_set himg).trans hRK_sym.le) bot_le
  -- Deduce `hypArea (Kstar \ invI ⁻¹' Kstar) = 0`, hence `Amax ≤ (hypArea (hypDisk S)).toReal`.
  clear hrot_dist hrot_left; have hKstar_inv : hypArea (Kstar \ invI ⁻¹' Kstar) = 0 := by
    clear hXc harea_usc hdiam_lim hJ_nonneg hJ_bdd; have hsub : Kstar \ invI ⁻¹' Kstar ⊆
        (Kstar \ reflC ⁻¹' Kstar) ∪ (reflC ⁻¹' (Kstar \ reflX ⁻¹' Kstar)) := by
      intro p ⟨hp, hnp⟩
      by_cases hcp : reflC p ∈ Kstar
      · right; refine ⟨hcp, fun hxp => hnp ?_⟩
        have : reflX (reflC p) = invI p := by ext <;> simp [reflX, reflC, invI, neg_div]
        change invI p ∈ Kstar; rwa [← this]
      · exact Or.inl ⟨hp, hcp⟩
    have hreflC_null : hypArea (Kstar ∩ reflC ⁻¹' (Kstar \ reflX ⁻¹' Kstar)) = 0 := by
      have hKm := hKstar_max.1.1.isClosed.measurableSet
      have hKX := hKstar_max.1.2.2.1
      let D1 := Kstar \ reflX ⁻¹' Kstar
      have hD1m : MeasurableSet D1 := hKm.diff (hKm.preimage (by fun_prop))
      let S2 := Kstar ∩ reflC ⁻¹' D1
      have hS2m : MeasurableSet S2 := hKm.inter (hD1m.preimage (by fun_prop))
      have himg : rot '' S2 ⊆ reflX ⁻¹' (rot '' D1) := by
        rintro _ ⟨p, ⟨hp, hpD⟩, rfl⟩
        change reflX (rot p) ∈ rot '' D1
        refine ⟨reflC p, hpD, ?_⟩
        have hpos : 0 < (reflX (rot p)).2 := hrot_pos p (hKX hp).1
        rw [← hconj p (hKX hp).1, hrot_right (reflX (rot p)) hpos]
      have h1 : hypArea S2 = hypArea (rot '' S2) := by
        symm; simpa [hypArea] using hrot_area S2 (fun _ => 1) hS2m fun p hp => (hKX hp.1).1
      have h2 : hypArea (rot '' D1) = 0 := by
        have : hypArea (rot '' D1) = hypArea D1 := by
          simpa [hypArea] using hrot_area D1 (fun _ => 1) hD1m fun p hp => (hKX hp.1).1
        rw [this]; exact hKstar_sym1
      rw [h1]
      refine le_antisymm ((lintegral_mono_set himg).trans ?_) bot_le
      have hmp : MeasurePreserving reflX volume volume := by
        rw [Measure.volume_eq_prod]
        exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
      have hemb : MeasurableEmbedding reflX :=
        MeasurableEquiv.measurableEmbedding
          { toEquiv := Equiv.prodCongr (Equiv.neg ℝ) (Equiv.refl ℝ)
            measurable_toFun := measurable_fst.neg.prodMk measurable_snd
            measurable_invFun := measurable_fst.neg.prodMk measurable_snd }
      have h4 : hypArea (reflX ⁻¹' (rot '' D1)) = hypArea (rot '' D1) := by
        dsimp [hypArea]
        have := hmp.setLIntegral_comp_preimage_emb hemb
          (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 ^ 2)⁻¹)) (rot '' D1)
        simpa [reflX] using this
      exact (h4.trans h2).le
    have hunion : Kstar \ invI ⁻¹' Kstar ⊆
        (Kstar \ reflC ⁻¹' Kstar) ∪ (Kstar ∩ reflC ⁻¹' (Kstar \ reflX ⁻¹' Kstar)) := by
      intro p hp
      rcases hsub hp with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ⟨hp.1, h2⟩
    refine le_antisymm ((lintegral_mono_set hunion).trans
      ((lintegral_union_le _ _ _).trans ?_)) bot_le
    change hypArea (Kstar \ reflC ⁻¹' Kstar) +
      hypArea (Kstar ∩ reflC ⁻¹' (Kstar \ reflX ⁻¹' Kstar)) ≤ 0
    rw [hKstar_sym2, hreflC_null, add_zero]
  have hKstar_sub_disk : Kstar ∩ invI ⁻¹' Kstar ⊆ hypDisk S := by
    clear hXc harea_usc hdiam_lim hJ_nonneg hJ_bdd hJ_sym hrot_pos hconj; intro p ⟨hp, hip⟩
    have hy : 0 < p.2 := (hKstar_max.1.2.2.1 hp).1
    refine ⟨hy, ?_⟩
    have hd := hKstar_max.1.2.2.2 p hp (invI p) hip
    -- Let `c = (p.1² + p.2² + 1) / (2 p.2) ≥ 1`; then `hypDistSq p (invI p) = 4 (c² - 1)`.
    let c : ℝ := (p.1 ^ 2 + p.2 ^ 2 + 1) / (2 * p.2)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hid1 : hypDistSq p (invI p) = 4 * (c ^ 2 - 1) := by
      have hr : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
      have hy' : p.2 ≠ 0 := hy.ne'
      dsimp [hypDistSq, invI, c]; field_simp; ring
    have hid2 : hypDistSq p (0, 1) = 2 * (c - 1) := by
      have hy' : p.2 ≠ 0 := hy.ne'
      dsimp [hypDistSq, c]; field_simp; ring
    rw [hid1] at hd
    have hc_le : c ≤ √(1 + S ^ 2) :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; linarith) (Real.sqrt_nonneg _)
    rw [hid2]; linarith
  have hAmax_le : ENNReal.ofReal Amax ≤ ENNReal.ofReal (2 * π * (√(1 + S ^ 2) - 1)) := by
    clear hXc harea_usc hdiam_lim hJ_bdd; have hKm := hKstar_max.1.1.isClosed.measurableSet
    have hIm : MeasurableSet (invI ⁻¹' Kstar) := hKm.preimage (by fun_prop)
    have heq : hypArea Kstar = hypArea (Kstar ∩ invI ⁻¹' Kstar) := by
      have := lintegral_inter_add_sdiff (μ := volume)
        (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 ^ 2)⁻¹)) Kstar hIm
      change hypArea (Kstar ∩ invI ⁻¹' Kstar) + hypArea (Kstar \ invI ⁻¹' Kstar) = hypArea Kstar
        at this
      rw [hKstar_inv, add_zero] at this
      exact this.symm
    have hfK : hypArea Kstar ≠ ⊤ :=
      ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set hKstar_max.1.2.2.1)
    rw [← hKstar_max.2, ENNReal.ofReal_toReal hfK, heq, ← hypArea_disk hS]
    exact lintegral_mono_set hKstar_sub_disk
  -- Step 4: For arbitrary measurable `E ⊆ ℍ²` with `diam ≤ 2R`, translate any point `p0 ∈ K ⊆ E`
  -- to `(0, 1)` by `(x, y) ↦ ((x - p0.1)/p0.2, y/p0.2)` to place `K` in `Adm`.
  by_cases hEne : E.Nonempty
  · obtain ⟨p0, hp0⟩ := hEne
    have hy0 : 0 < p0.2 := hEsub p0 hp0
    let tr : ℝ × ℝ → ℝ × ℝ := fun p => ((p.1 - p0.1) / p0.2, p.2 / p0.2)
    have htr_sub : tr '' E ⊆ X := by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨div_pos (hEsub p hp) hy0, ?_⟩
      rw [hB_rad]
      have hid : hypDistSq (tr p) (0, 1) = hypDistSq p p0 := by
        have h1 : p0.2 ≠ 0 := hy0.ne'; have h2 : p.2 ≠ 0 := (hEsub p hp).ne'
        dsimp [hypDistSq, tr]; field_simp; ring
      rw [hid]; exact hdiam p hp p0 hp0
    have htr_area : ∀ A : Set (ℝ × ℝ), MeasurableSet A → hypArea (tr '' A) = hypArea A := by
      intro A hAm
      let dtr : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        p0.2⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)
      have htrd : ∀ p, HasFDerivAt tr dtr p := fun p => by
        have h1 : HasFDerivAt (fun q : ℝ × ℝ => p0.2⁻¹ * (q.1 - p0.1))
            (p0.2⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub
            (hasFDerivAt_const p0.1 p)).const_mul p0.2⁻¹).congr_fderiv
            (ContinuousLinearMap.ext fun q => by simp)
        have h2 : HasFDerivAt (fun q : ℝ × ℝ => p0.2⁻¹ * q.2)
            (p0.2⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul p0.2⁻¹).congr_fderiv
            (ContinuousLinearMap.ext fun q => by simp)
        have htr_eq : tr = fun q : ℝ × ℝ => (p0.2⁻¹ * (q.1 - p0.1), p0.2⁻¹ * q.2) := by
          ext q <;> simp [tr, div_eq_inv_mul]
        rw [htr_eq]
        exact (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun q => by ext <;> simp [dtr])
      have hdet : |dtr.det| = (p0.2 ^ 2)⁻¹ := by
        change |dtr.toLinearMap.det| = _
        have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
        rw [show dtr.toLinearMap = p0.2⁻¹ • LinearMap.id by rfl,
          LinearMap.det_smul, LinearMap.det_id, mul_one, hfr, inv_pow, abs_of_pos (by positivity)]
      have hinj : InjOn tr A := by
        rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
        simp only [tr, Prod.mk.injEq, div_left_inj' hy0.ne'] at heq
        exact Prod.ext (by linarith) heq.2
      rw [hypArea, hypArea, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAm
        (fun p _ => (htrd p).hasFDerivWithinAt) hinj]
      refine setLIntegral_congr_fun hAm fun p _ => ?_
      rw [hdet, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [tr]; have : p0.2 ≠ 0 := hy0.ne'; field_simp
    have htr_m : MeasurableSet (tr '' E) := by
      have heq : tr '' E = (fun q : ℝ × ℝ => (q.1 * p0.2 + p0.1, q.2 * p0.2)) ⁻¹' E := by
        ext ⟨u, v⟩; simp only [tr, mem_image, mem_preimage, Prod.exists, Prod.mk.injEq]
        constructor
        · rintro ⟨x, y, hxy, rfl, rfl⟩
          have : p0.2 ≠ 0 := hy0.ne'
          convert hxy using 2 <;> (field_simp; try ring)
        · intro h
          refine ⟨u * p0.2 + p0.1, v * p0.2, h, ?_, ?_⟩ <;>
            (have : p0.2 ≠ 0 := hy0.ne'; field_simp; try ring)
      rw [heq]; exact hEm.preimage (by fun_prop)
    rw [← htr_area E hEm]
    -- Inner regularity of `μh` on `tr '' E ⊆ X`.
    let μh : Measure (ℝ × ℝ) := volume.withDensity fun p => ENNReal.ofReal ((p.2 ^ 2)⁻¹)
    have : ∀ u < μh (tr '' E), u ≤ ENNReal.ofReal Amax := by
      intro u hu
      obtain ⟨K, hKs, hKc, huK⟩ := htr_m.exists_lt_isCompact hu
      let K' := insert (0, 1) K
      have h01 : ((0 : ℝ), (1 : ℝ)) ∈ tr '' E :=
        ⟨p0, hp0, by ext <;> dsimp [tr] <;> simp [div_self hy0.ne']⟩
      have hK's : K' ⊆ tr '' E := insert_subset h01 hKs
      have hK'adm : K' ∈ Adm := by
        refine ⟨hKc.insert _, insert_nonempty _ _, hK's.trans htr_sub, fun q1 h1 q2 h2 => ?_⟩
        obtain ⟨p1, hp1, rfl⟩ := hK's h1
        obtain ⟨p2, hp2, rfl⟩ := hK's h2
        have hid : hypDistSq (tr p1) (tr p2) = hypDistSq p1 p2 := by
          have ha : p0.2 ≠ 0 := hy0.ne'
          have hb : p1.2 ≠ 0 := (hEsub p1 hp1).ne'
          have hc : p2.2 ≠ 0 := (hEsub p2 hp2).ne'
          dsimp [hypDistSq, tr]; field_simp; ring
        rw [hid]; exact hdiam p1 hp1 p2 hp2
      have hle : hypArea K' ≤ ENNReal.ofReal Amax := by
        have hfK' : hypArea K' ≠ ⊤ :=
          ne_top_of_le_ne_top hXarea_fin (lintegral_mono_set hK'adm.2.2.1)
        rw [← ENNReal.ofReal_toReal hfK']
        exact ENNReal.ofReal_le_ofReal (le_ciSup hAdm_bdd ⟨K', hK'adm⟩)
      exact (huK.le.trans ((measure_mono (subset_insert _ _)).trans_eq
        (withDensity_apply _ (hKc.insert _).isClosed.measurableSet))).trans hle
    have hμ_le : μh (tr '' E) ≤ ENNReal.ofReal Amax := by
      by_contra h; have hlt := not_le.mp h
      obtain ⟨w, hw1, hw2⟩ := exists_between hlt
      exact (this w hw2).not_gt hw1
    rw [withDensity_apply _ htr_m] at hμ_le
    exact hμ_le.trans hAmax_le
  · simp [not_nonempty_iff_eq_empty.mp hEne, hypArea]

/-! ### Part III: `SL(2, ℝ)` periodic Riccati monodromy and circle-cotangent inequality -/

noncomputable def arccot (x : ℝ) : ℝ := π / 2 - Real.arctan x

lemma arccot_pos (x : ℝ) : 0 < arccot x :=
  sub_pos.mpr (Real.arctan_lt_pi_div_two x)

lemma arccot_lt_pi (x : ℝ) : arccot x < π := by
  have := Real.neg_pi_div_two_lt_arctan x
  dsimp [arccot]; linarith

private lemma arccot_strictAnti : StrictAnti arccot := fun _ _ h =>
  sub_lt_sub_left (Real.arctan_strictMono h) (π / 2)

lemma sin_arccot (x : ℝ) : Real.sin (arccot x) = (√(1 + x ^ 2))⁻¹ := by
  rw [arccot, Real.sin_pi_div_two_sub, Real.cos_arctan, one_div]

lemma cos_arccot (x : ℝ) : Real.cos (arccot x) = x / √(1 + x ^ 2) := by
  rw [arccot, Real.cos_pi_div_two_sub, Real.sin_arctan]

private lemma cot_arccot (x : ℝ) : Real.cos (arccot x) / Real.sin (arccot x) = x := by
  rw [cos_arccot, sin_arccot, div_inv_eq_mul, div_mul_cancel₀ _ (by positivity)]

private lemma hasDerivAt_arccot (x : ℝ) : HasDerivAt arccot (-(1 + x ^ 2)⁻¹) x :=
  ((Real.hasDerivAt_arctan x).const_sub (π / 2)).congr_deriv (by simp)

lemma cot_sub_cot {a b : ℝ} (ha : Real.sin a ≠ 0) (hb : Real.sin b ≠ 0) :
    Real.cos a / Real.sin a - Real.cos b / Real.sin b =
      Real.sin (b - a) / (Real.sin a * Real.sin b) := by
  rw [Real.sin_sub]; field_simp

private lemma cot_add_cot {a b : ℝ} (ha : Real.sin a ≠ 0) (hb : Real.sin b ≠ 0) :
    Real.cos a / Real.sin a + Real.cos b / Real.sin b =
      Real.sin (a + b) / (Real.sin a * Real.sin b) := by
  rw [Real.sin_add]; field_simp; ring

lemma one_add_cot_sq {a : ℝ} (ha : Real.sin a ≠ 0) :
    1 + (Real.cos a / Real.sin a) ^ 2 = (Real.sin a ^ 2)⁻¹ := by
  field_simp
  linear_combination Real.sin_sq_add_cos_sq a

private lemma cot_strictAntiOn :
    StrictAntiOn (fun θ : ℝ => Real.cos θ / Real.sin θ) (Ioo 0 π) := by
  intro a ha b hb hab
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have hsub : Real.cos a / Real.sin a - Real.cos b / Real.sin b =
      Real.sin (b - a) / (Real.sin a * Real.sin b) := cot_sub_cot hsa.ne' hsb.ne'
  have hpos : 0 < Real.sin (b - a) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha.1, hb.2])
  have : 0 < Real.cos a / Real.sin a - Real.cos b / Real.sin b := by rw [hsub]; positivity
  linarith

private lemma hasDerivAt_cot {θ : ℝ} (h : Real.sin θ ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.cos s / Real.sin s)
      (-(1 + (Real.cos θ / Real.sin θ) ^ 2)) θ := by
  refine ((Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) h).congr_deriv ?_
  field_simp; ring

private lemma sin_ge_of_mem_Icc {δ θ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ π / 2)
    (hθ : θ ∈ Icc δ (π - δ)) : Real.sin δ ≤ Real.sin θ := by
  rcases le_total θ (π / 2) with h1 | h1
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1 hθ.1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hθ.2])

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

def matNorm (M : Mat2) : ℝ :=
  max (max |M 0 0| |M 0 1|) (max |M 1 0| |M 1 1|)

lemma abs_le_matNorm (M : Mat2) (i j : Fin 2) : |M i j| ≤ matNorm M := by
  dsimp [matNorm]
  fin_cases i <;> fin_cases j
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

lemma matNorm_nonneg (M : Mat2) : 0 ≤ matNorm M :=
  (abs_nonneg (M 0 0)).trans (abs_le_matNorm M 0 0)

private lemma matNorm_le_iff {M : Mat2} {B : ℝ} :
    matNorm M ≤ B ↔ ∀ i j, |M i j| ≤ B := by
  constructor
  · exact fun h i j => (abs_le_matNorm M i j).trans h
  · intro h; exact max_le (max_le (h 0 0) (h 0 1)) (max_le (h 1 0) (h 1 1))

private lemma abs_mul_entry_le (M N : Mat2) (i j : Fin 2) :
    |(M * N) i j| ≤ 2 * matNorm M * matNorm N := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : |M i 0 * N 0 j| ≤ matNorm M * matNorm N := by
    rw [abs_mul]; exact mul_le_mul (abs_le_matNorm M i 0) (abs_le_matNorm N 0 j)
      (abs_nonneg _) (matNorm_nonneg M)
  have h1 : |M i 1 * N 1 j| ≤ matNorm M * matNorm N := by
    rw [abs_mul]; exact mul_le_mul (abs_le_matNorm M i 1) (abs_le_matNorm N 1 j)
      (abs_nonneg _) (matNorm_nonneg M)
  linarith [abs_add_le (M i 0 * N 0 j) (M i 1 * N 1 j)]

def adj2 (M : Mat2) : Mat2 := !![M 1 1, -M 0 1; -M 1 0, M 0 0]

private lemma adj2_mul_eq_one {M : Mat2} (h : M.det = 1) : adj2 M * M = 1 := by
  rw [Matrix.det_fin_two] at h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma mul_adj2_eq_one {M : Mat2} (h : M.det = 1) : M * adj2 M = 1 := by
  rw [Matrix.det_fin_two] at h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- Elementary one-dimensional Gronwall inequality on `[0, b]`. -/
private lemma gronwall_1d {φ : ℝ → ℝ} {a K b : ℝ} (hb : 0 ≤ b) (_ha : 0 ≤ a) (hK : 0 ≤ K)
    (hcont : ContinuousOn φ (Icc 0 b))
    (hle : ∀ u ∈ Icc 0 b, φ u ≤ a + K * ∫ t in (0 : ℝ)..u, φ t) :
    ∀ u ∈ Icc 0 b, φ u ≤ a * Real.exp (K * u) := by
  let Ψ : ℝ → ℝ := fun u => a + K * ∫ t in (0 : ℝ)..u, φ t
  let g : ℝ → ℝ := fun u => Ψ u * Real.exp (-K * u)
  have hΨd : ∀ u ∈ Ioo 0 b, HasDerivAt Ψ (K * φ u) u := by
    intro u hu
    have hint : IntervalIntegrable φ volume 0 u :=
      (hcont.mono (Icc_subset_Icc_right hu.2.le)).intervalIntegrable_of_Icc hu.1.le
    have hd : HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, φ t) (φ u) u :=
      intervalIntegral.integral_hasDerivAt_right hint
        ⟨Ioo 0 b, Ioo_mem_nhds hu.1 hu.2,
          ((hcont.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
            Ioo_subset_Icc_self).aestronglyMeasurable⟩
        (hcont.continuousAt (Icc_mem_nhds hu.1 hu.2))
    exact (hd.const_mul K).const_add a
  have hgd : ∀ u ∈ Ioo 0 b, HasDerivAt g (K * (φ u - Ψ u) * Real.exp (-K * u)) u := by
    intro u hu
    have he : HasDerivAt (fun s => Real.exp (-K * s)) (-K * Real.exp (-K * u)) u :=
      (((hasDerivAt_id u).const_mul (-K)).exp).congr_deriv (by simp; ring)
    exact ((hΨd u hu).mul he).congr_deriv (by ring)
  have hgcont : ContinuousOn g (Icc 0 b) := by
    have hprim : ContinuousOn (fun u => ∫ t in (0 : ℝ)..u, φ t) (uIcc 0 b) :=
      intervalIntegral.continuousOn_primitive_interval'
        (hcont.intervalIntegrable_of_Icc hb) left_mem_uIcc
    refine (continuousOn_const.add (continuousOn_const.mul (hprim.mono ?_))).mul (by fun_prop)
    rw [uIcc_of_le hb]
  have hanti : AntitoneOn g (Icc 0 b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hgcont ?_ ?_
    · rw [interior_Icc]; exact fun u hu => (hgd u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro u hu
      rw [(hgd u hu).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hK (sub_nonpos.mpr (hle u ⟨hu.1.le, hu.2.le⟩)))
        (Real.exp_nonneg _)
  intro u hu
  have hgu : g u ≤ a := by
    have := hanti ⟨le_rfl, hb⟩ hu hu.1
    simpa [g, Ψ] using this
  have hΨu : Ψ u ≤ a * Real.exp (K * u) := by
    calc Ψ u = g u * Real.exp (K * u) := by
          dsimp [g]; rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ a * Real.exp (K * u) := mul_le_mul_of_nonneg_right hgu (Real.exp_nonneg _)
  exact (hle u hu).trans hΨu

private noncomputable def picard2 (A : ℝ → Mat2) : ℕ → ℝ → Mat2
  | 0, _ => 1
  | n + 1, u => Matrix.of fun i j =>
      (1 : Mat2) i j + ∫ t in (0 : ℝ)..u, (A t * picard2 A n t) i j

private lemma picard2_cont {A : ℝ → Mat2} (hA : ∀ i j, Continuous fun t => A t i j) :
    ∀ n i j, Continuous fun u => picard2 A n u i j
  | 0, _, _ => continuous_const
  | n + 1, i, j => by
    have hmul : Continuous fun t => (A t * picard2 A n t) i j := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hA i 0).mul (picard2_cont hA n 0 j)).add ((hA i 1).mul (picard2_cont hA n 1 j))
    have hprim : Continuous fun u => ∫ t in (0 : ℝ)..u, (A t * picard2 A n t) i j :=
      intervalIntegral.continuous_primitive (fun a b => hmul.intervalIntegrable a b) 0
    exact continuous_const.add hprim

private lemma picard2_step_bound {A : ℝ → Mat2} (hA : ∀ i j, Continuous fun t => A t i j)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hbdd : ∀ t ∈ Icc (-R) R, matNorm (A t) ≤ L) :
    ∀ (n : ℕ), ∀ u ∈ Icc (-R) R,
      matNorm (picard2 A (n + 1) u - picard2 A n u) ≤
        (2 * L * |u|) ^ (n + 1) / ((n + 1).factorial : ℝ)
  | 0, u, hu => by
    refine matNorm_le_iff.mpr fun i j => ?_
    have hsub : (picard2 A 1 u - picard2 A 0 u) i j = ∫ t in (0 : ℝ)..u, A t i j := by
      simp [picard2]
    rw [hsub, Nat.factorial_one, Nat.cast_one, div_one, pow_one]
    have h1 : |∫ t in (0 : ℝ)..u, A t i j| ≤ L * |u - 0| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Real.norm_eq_abs]
      have htR : t ∈ Icc (-R) R := by
        rcases Set.mem_uIoc.mp ht with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact (abs_le_matNorm (A t) i j).trans (hbdd t htR)
    rw [sub_zero] at h1
    linarith [mul_nonneg hL (abs_nonneg u)]
  | n + 1, u, hu => by
    have ih := picard2_step_bound hA hR hL hbdd n
    refine matNorm_le_iff.mpr fun i j => ?_
    let g : ℝ → ℝ := fun t => (A t * (picard2 A (n + 1) t - picard2 A n t)) i j
    have hg_cont : Continuous g := by
      simp only [g, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]
      exact ((hA i 0).mul ((picard2_cont hA (n + 1) 0 j).sub (picard2_cont hA n 0 j))).add
        ((hA i 1).mul ((picard2_cont hA (n + 1) 1 j).sub (picard2_cont hA n 1 j)))
    have hsub : (picard2 A (n + 2) u - picard2 A (n + 1) u) i j = ∫ t in (0 : ℝ)..u, g t := by
      have h1 : Continuous fun t => (A t * picard2 A (n + 1) t) i j := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hA i 0).mul (picard2_cont hA (n + 1) 0 j)).add
          ((hA i 1).mul (picard2_cont hA (n + 1) 1 j))
      have h2 : Continuous fun t => (A t * picard2 A n t) i j := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hA i 0).mul (picard2_cont hA n 0 j)).add
          ((hA i 1).mul (picard2_cont hA n 1 j))
      change ((1 : Mat2) i j + ∫ t in (0 : ℝ)..u, (A t * picard2 A (n + 1) t) i j) -
        ((1 : Mat2) i j + ∫ t in (0 : ℝ)..u, (A t * picard2 A n t) i j) = _
      rw [add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (h1.intervalIntegrable 0 u) (h2.intervalIntegrable 0 u)]
      exact intervalIntegral.integral_congr fun t _ => by simp [g, Matrix.mul_sub]
    rw [hsub]
    have hg_le : ∀ t ∈ Icc (-R) R,
        |g t| ≤ 2 * L * ((2 * L * |t|) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      intro t ht
      refine (abs_mul_entry_le _ _ i j).trans ?_
      have := hbdd t ht; have := ih t ht
      have := matNorm_nonneg (picard2 A (n + 1) t - picard2 A n t)
      nlinarith
    have hpow_int : ∀ a : ℝ, 0 ≤ a →
        ∫ s in (0 : ℝ)..a, 2 * L * ((2 * L * s) ^ (n + 1) / ((n + 1).factorial : ℝ)) =
          (2 * L * a) ^ (n + 2) / ((n + 2).factorial : ℝ) := by
      intro a _
      let F : ℝ → ℝ := fun s => (2 * L * s) ^ (n + 2) / ((n + 2).factorial : ℝ)
      have hFd : ∀ s ∈ uIcc 0 a,
          HasDerivAt F (2 * L * ((2 * L * s) ^ (n + 1) / ((n + 1).factorial : ℝ))) s := by
        intro s _
        have h1 : HasDerivAt (fun r : ℝ => (2 * L * r) ^ (n + 2))
            (((n + 2 : ℕ) : ℝ) * (2 * L * s) ^ (n + 1) * (2 * L)) s := by
          exact (((hasDerivAt_id s).const_mul (2 * L)).pow (n + 2)).congr_deriv (by simp)
        refine (h1.div_const ((n + 2).factorial : ℝ)).congr_deriv ?_
        have hfac : ((n + 2).factorial : ℝ) =
            ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hf1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hfac]; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
        ((by fun_prop : Continuous fun s : ℝ =>
          2 * L * ((2 * L * s) ^ (n + 1) / ((n + 1).factorial : ℝ))).intervalIntegrable 0 a)]
      simp [F]
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0, ← hpow_int u hu0]
      refine (intervalIntegral.abs_integral_le_integral_abs hu0).trans ?_
      refine intervalIntegral.integral_mono_on hu0 (hg_cont.abs.intervalIntegrable 0 u)
        ((by fun_prop : Continuous _).intervalIntegrable 0 u) fun t ht => ?_
      simpa [abs_of_nonneg ht.1] using hg_le t ⟨by linarith [ht.1], ht.2.trans hu.2⟩
    · have hmu : 0 ≤ -u := by linarith
      rw [abs_of_nonpos hu0, ← hpow_int (-u) hmu, intervalIntegral.integral_symm, abs_neg]
      calc |∫ t in u..(0 : ℝ), g t| ≤ ∫ t in u..(0 : ℝ), |g t| :=
            intervalIntegral.abs_integral_le_integral_abs hu0
        _ ≤ ∫ t in u..(0 : ℝ),
              2 * L * ((2 * L * (-t)) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
            refine intervalIntegral.integral_mono_on hu0 (hg_cont.abs.intervalIntegrable u 0)
              ((by fun_prop : Continuous _).intervalIntegrable u 0) fun t ht => ?_
            simpa [abs_of_nonpos ht.2] using hg_le t ⟨hu.1.trans ht.1, by linarith [ht.2]⟩
        _ = ∫ s in (0 : ℝ)..(-u),
              2 * L * ((2 * L * s) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
            have hc := intervalIntegral.integral_comp_neg
              (fun s : ℝ => 2 * L * ((2 * L * s) ^ (n + 1) / ((n + 1).factorial : ℝ)))
              (a := u) (b := 0)
            simpa only [neg_zero, mul_neg] using hc

/-- Global existence and Liouville determinant formula for `2 × 2` traceless linear ODEs. -/
private lemma linear_ode_2x2 (A : ℝ → Mat2) (hA : ∀ i j, Continuous fun t => A t i j)
    (htr : ∀ u, (A u).trace = 0) :
    ∃ X : ℝ → Mat2, X 0 = 1 ∧ (∀ u i j, HasDerivAt (fun t => X t i j) ((A u * X u) i j) u) ∧
      ∀ u, (X u).det = 1 := by
  have hAnorm_cont : Continuous fun t => matNorm (A t) :=
    ((hA 0 0).abs.max (hA 0 1).abs).max ((hA 1 0).abs.max (hA 1 1).abs)
  let X : ℝ → Mat2 := fun u =>
    Matrix.of fun i j => Filter.limUnder atTop fun n => picard2 A n u i j
  have hunif : ∀ R : ℝ, 0 ≤ R → ∀ i j,
      TendstoUniformlyOn (fun n u => picard2 A n u i j) (fun u => X u i j) atTop (Icc (-R) R) := by
    intro R hR i j
    obtain ⟨t0, -, ht0⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith : -R ≤ R)) hAnorm_cont.continuousOn
    let L : ℝ := matNorm (A t0)
    have hL : 0 ≤ L := matNorm_nonneg _
    have hbdd : ∀ t ∈ Icc (-R) R, matNorm (A t) ≤ L := fun t ht => ht0 ht
    let d : ℕ → ℝ := fun n => (2 * L * R) ^ (n + 1) / ((n + 1).factorial : ℝ)
    have hd_nn : ∀ n, 0 ≤ d n := fun n => by dsimp [d]; positivity
    have hd_sum : Summable d :=
      (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (2 * L * R))
    have hstep : ∀ n, ∀ u ∈ Icc (-R) R,
        dist (picard2 A n u i j) (picard2 A (n + 1) u i j) ≤ d n := by
      intro n u hu
      rw [Real.dist_eq, abs_sub_comm]
      refine ((abs_le_matNorm _ i j).trans (picard2_step_bound hA hR hL hbdd n u hu)).trans ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (by positivity)) _
    have htend : ∀ u ∈ Icc (-R) R, Tendsto (fun n => picard2 A n u i j) atTop (𝓝 (X u i j)) := by
      intro u hu
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_dist_le_of_summable d (fun n => hstep n u hu) hd_sum)
      simpa [X, hy.limUnder_eq] using hy
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_sum_nat_add d) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn u hu => ?_⟩
    have hdist_m : ∀ m : ℕ, n ≤ m →
        dist (picard2 A n u i j) (picard2 A m u i j) ≤ ∑' k : ℕ, d (k + N) := by
      intro m hnm
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
      clear hnm
      have hfin : dist (picard2 A n u i j) (picard2 A (n + r) u i j) ≤
          ∑ k ∈ Finset.range r, d (k + n) := by
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Finset.sum_range_succ]
          refine (dist_triangle _ (picard2 A (n + r) u i j) _).trans (add_le_add ihr (?_ : _ ≤
            d (r + n)))
          rw [add_comm r n]; exact hstep (n + r) u hu
      refine (hfin.trans ((hd_sum.comp_injective (add_left_injective n)).sum_le_tsum
        (Finset.range r) fun _ _ => hd_nn _)).trans ?_
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
      have heq : (∑' k : ℕ, d (k + (N + s))) = ∑' k : ℕ, d (k + s + N) :=
        tsum_congr fun k => by ring_nf
      rw [heq]
      have hsplit := (hd_sum.comp_injective (add_left_injective N)).sum_add_tsum_nat_add s
      have hsnn : 0 ≤ ∑ k ∈ Finset.range s, d (k + N) :=
        Finset.sum_nonneg fun k _ => hd_nn (k + N)
      dsimp only [Function.comp_def] at hsplit
      linarith
    have hlim_d : dist (X u i j) (picard2 A n u i j) ≤ ∑' k : ℕ, d (k + N) := by
      rw [dist_comm]
      exact le_of_tendsto (tendsto_const_nhds.dist (htend u hu))
        (Filter.eventually_atTop.mpr ⟨n, hdist_m⟩)
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => hd_nn (k + N))] at hN'
    exact lt_of_le_of_lt hlim_d hN'
  have hXcont : ∀ i j, Continuous fun u => X u i j := by
    intro i j; rw [continuous_iff_continuousAt]; intro u
    let R : ℝ := |u| + 1
    have hco : ContinuousOn (fun s => X s i j) (Icc (-R) R) :=
      (hunif R (by positivity) i j).continuousOn
        (Eventually.of_forall fun n =>
          (picard2_cont hA n i j).continuousOn (s := Icc (-R) R)).frequently
    exact hco.continuousAt (Icc_mem_nhds (by have := neg_abs_le u; dsimp [R]; linarith)
      (by have := le_abs_self u; dsimp [R]; linarith))
  have hXint : ∀ u i j, X u i j = (1 : Mat2) i j + ∫ t in (0 : ℝ)..u, (A t * X t) i j := by
    intro u i j
    let R : ℝ := |u| + 1
    have hR : 0 ≤ R := by positivity
    obtain ⟨t0, -, ht0⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith : -R ≤ R)) hAnorm_cont.continuousOn
    let L : ℝ := matNorm (A t0)
    have huR : u ∈ Icc (-R) R :=
      ⟨by have := neg_abs_le u; dsimp [R]; linarith, by have := le_abs_self u; dsimp [R]; linarith⟩
    have hpt : Tendsto (fun n => picard2 A (n + 1) u i j) atTop (𝓝 (X u i j)) :=
      ((hunif R hR i j).tendsto_at huR).comp (tendsto_add_atTop_nat 1)
    have hint_t : Tendsto (fun n => ∫ t in (0 : ℝ)..u, (A t * picard2 A n t) i j) atTop
        (𝓝 (∫ t in (0 : ℝ)..u, (A t * X t) i j)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let η : ℝ := ε / (2 * (L + 1) * R)
      have hη : 0 < η := div_pos hε (by have := matNorm_nonneg (A t0); positivity)
      obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hunif R hR 0 j) η hη)
      obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hunif R hR 1 j) η hη)
      refine ⟨max N0 N1, fun n hn => ?_⟩
      have h1 : Continuous fun t => (A t * picard2 A n t) i j := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hA i 0).mul (picard2_cont hA n 0 j)).add ((hA i 1).mul (picard2_cont hA n 1 j))
      have h2 : Continuous fun t => (A t * X t) i j := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hA i 0).mul (hXcont 0 j)).add ((hA i 1).mul (hXcont 1 j))
      rw [Real.dist_eq, ← intervalIntegral.integral_sub (h1.intervalIntegrable 0 u)
        (h2.intervalIntegrable 0 u)]
      have hle : |∫ t in (0 : ℝ)..u, ((A t * picard2 A n t) i j - (A t * X t) i j)| ≤
          (2 * L * η) * |u - 0| := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
        rw [Real.norm_eq_abs]
        have htR : t ∈ Icc (-R) R := by
          rcases Set.mem_uIoc.mp ht with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
            exact ⟨by linarith [huR.1], by linarith [huR.2]⟩
        have hd0 : |picard2 A n t 0 j - X t 0 j| ≤ η := by
          rw [abs_sub_comm]; exact (hN0 n ((le_max_left _ _).trans hn) t htR).le
        have hd1 : |picard2 A n t 1 j - X t 1 j| ≤ η := by
          rw [abs_sub_comm]; exact (hN1 n ((le_max_right _ _).trans hn) t htR).le
        have hAt : matNorm (A t) ≤ L := ht0 htR
        have heq : (A t * picard2 A n t) i j - (A t * X t) i j =
            A t i 0 * (picard2 A n t 0 j - X t 0 j) +
            A t i 1 * (picard2 A n t 1 j - X t 1 j) := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
        rw [heq]
        have b0 : |A t i 0 * (picard2 A n t 0 j - X t 0 j)| ≤ L * η := by
          rw [abs_mul]; exact mul_le_mul ((abs_le_matNorm (A t) i 0).trans hAt) hd0
            (abs_nonneg _) (matNorm_nonneg _)
        have b1 : |A t i 1 * (picard2 A n t 1 j - X t 1 j)| ≤ L * η := by
          rw [abs_mul]; exact mul_le_mul ((abs_le_matNorm (A t) i 1).trans hAt) hd1
            (abs_nonneg _) (matNorm_nonneg _)
        linarith [abs_add_le (A t i 0 * (picard2 A n t 0 j - X t 0 j))
          (A t i 1 * (picard2 A n t 1 j - X t 1 j))]
      refine lt_of_le_of_lt hle ?_
      have hL0 : 0 ≤ L := matNorm_nonneg _
      have hu_lt : |u - 0| < R := by rw [sub_zero]; dsimp [R]; linarith
      calc 2 * L * η * |u - 0| < 2 * (L + 1) * η * R := by
            have : 2 * L * |u - 0| < 2 * (L + 1) * R := by nlinarith [abs_nonneg (u - 0)]
            nlinarith
        _ = ε := by
            have : 0 < L + 1 := by linarith
            have : 0 < R := by dsimp [R]; positivity
            dsimp [η]; field_simp
    exact tendsto_nhds_unique hpt (by simpa [picard2] using hint_t.const_add ((1 : Mat2) i j))
  clear hAnorm_cont hunif; have hX0 : X 0 = 1 := by ext i j; simp [hXint 0 i j]
  have hXd : ∀ u i j, HasDerivAt (fun t => X t i j) ((A u * X u) i j) u := by
    intro u i j
    have hmul : Continuous fun t => (A t * X t) i j := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hA i 0).mul (hXcont 0 j)).add ((hA i 1).mul (hXcont 1 j))
    have hd : HasDerivAt (fun s => (1 : Mat2) i j + ∫ t in (0 : ℝ)..s, (A t * X t) i j)
        ((A u * X u) i j) u := by
      simpa using (intervalIntegral.integral_hasDerivAt_right (hmul.intervalIntegrable 0 u)
        (hmul.stronglyMeasurableAtFilter volume (𝓝 u)) hmul.continuousAt).const_add ((1 : Mat2) i j)
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => hXint s i j)
  clear hXcont hXint; have hdet : ∀ u, (X u).det = 1 := by
    have hdd : ∀ u, HasDerivAt (fun t => (X t).det) 0 u := by
      intro u
      have heq : (fun t => (X t).det) = fun t => X t 0 0 * X t 1 1 - X t 0 1 * X t 1 0 := by
        ext t; exact Matrix.det_fin_two (X t)
      rw [heq]
      refine (((hXd u 0 0).mul (hXd u 1 1)).sub ((hXd u 0 1).mul (hXd u 1 0))).congr_deriv ?_
      have ht := htr u; simp only [Matrix.trace_fin_two] at ht
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (X u 0 0 * X u 1 1 - X u 0 1 * X u 1 0) * ht
    intro u
    have := is_const_of_deriv_eq_zero (fun t => (hdd t).differentiableAt)
      (fun t => (hdd t).deriv) u 0
    simpa [hX0] using this
  exact ⟨X, hX0, hXd, hdet⟩

private lemma ode2_bound {A X : ℝ → Mat2} {b L : ℝ} (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hA : ∀ i j, Continuous fun t => A t i j) (hX0 : X 0 = 1)
    (hXd : ∀ u i j, HasDerivAt (fun t => X t i j) ((A u * X u) i j) u)
    (hbdd : ∀ u ∈ Icc 0 b, matNorm (A u) ≤ L) :
    ∀ u ∈ Icc 0 b, matNorm (X u) ≤ Real.exp (2 * L * u) := by
  have hXc : ∀ i j, Continuous fun t => X t i j := fun i j =>
    continuous_iff_continuousAt.mpr fun t => (hXd t i j).continuousAt
  have hnc : Continuous fun t => matNorm (X t) :=
    ((hXc 0 0).abs.max (hXc 0 1).abs).max ((hXc 1 0).abs.max (hXc 1 1).abs)
  have hle : ∀ u ∈ Icc 0 b, matNorm (X u) ≤ 1 + 2 * L * ∫ t in (0 : ℝ)..u, matNorm (X t) := by
    intro u hu
    refine matNorm_le_iff.mpr fun i j => ?_
    have hftc : X u i j - (1 : Mat2) i j = ∫ t in (0 : ℝ)..u, (A t * X t) i j := by
      have hm : Continuous fun t => (A t * X t) i j := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hA i 0).mul (hXc 0 j)).add ((hA i 1).mul (hXc 1 j))
      rw [← hX0, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hXd t i j)
        (hm.intervalIntegrable 0 u)]
    have h1 : |(1 : Mat2) i j| ≤ 1 := by fin_cases i <;> fin_cases j <;> simp
    have h2 : |∫ t in (0 : ℝ)..u, (A t * X t) i j| ≤
        2 * L * ∫ t in (0 : ℝ)..u, matNorm (X t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.abs_integral_le_integral_abs hu.1).trans ?_
      have hm : Continuous fun t => |(A t * X t) i j| := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact (((hA i 0).mul (hXc 0 j)).add ((hA i 1).mul (hXc 1 j))).abs
      refine intervalIntegral.integral_mono_on hu.1 (hm.intervalIntegrable 0 u)
        ((hnc.const_mul (2 * L)).intervalIntegrable 0 u) fun t ht => ?_
      refine (abs_mul_entry_le _ _ i j).trans ?_
      have := hbdd t ⟨ht.1, ht.2.trans hu.2⟩; have := matNorm_nonneg (X t); nlinarith
    have h3 : |X u i j| ≤ |(1 : Mat2) i j| + |X u i j - (1 : Mat2) i j| := by
      simpa using abs_add_le ((1 : Mat2) i j) (X u i j - (1 : Mat2) i j)
    rw [hftc] at h3; linarith
  simpa using gronwall_1d hb zero_le_one (by positivity) hnc.continuousOn hle

private lemma ode2_diff {A B X Y : ℝ → Mat2} {b L ε : ℝ} (hb : 0 ≤ b) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hA : ∀ i j, Continuous fun t => A t i j) (hB : ∀ i j, Continuous fun t => B t i j)
    (hX0 : X 0 = 1) (hY0 : Y 0 = 1)
    (hXd : ∀ u i j, HasDerivAt (fun t => X t i j) ((A u * X u) i j) u)
    (hYd : ∀ u i j, HasDerivAt (fun t => Y t i j) ((B u * Y u) i j) u)
    (hAb : ∀ u ∈ Icc 0 b, matNorm (A u) ≤ L) (hBb : ∀ u ∈ Icc 0 b, matNorm (B u) ≤ L)
    (hAB : ∀ u ∈ Icc 0 b, matNorm (A u - B u) ≤ ε) :
    ∀ u ∈ Icc 0 b,
      matNorm (X u - Y u) ≤ 2 * b * ε * Real.exp (2 * L * b) * Real.exp (2 * L * u) := by
  have hXc : ∀ i j, Continuous fun t => X t i j := fun i j =>
    continuous_iff_continuousAt.mpr fun t => (hXd t i j).continuousAt
  have hYc : ∀ i j, Continuous fun t => Y t i j := fun i j =>
    continuous_iff_continuousAt.mpr fun t => (hYd t i j).continuousAt
  have hYb := ode2_bound hb hL hB hY0 hYd hBb
  have hdc : Continuous fun t => matNorm (X t - Y t) :=
    (((hXc 0 0).sub (hYc 0 0)).abs.max ((hXc 0 1).sub (hYc 0 1)).abs).max
    (((hXc 1 0).sub (hYc 1 0)).abs.max ((hXc 1 1).sub (hYc 1 1)).abs)
  let a0 : ℝ := 2 * b * ε * Real.exp (2 * L * b)
  refine gronwall_1d hb (by positivity) (by positivity) hdc.continuousOn fun u hu => ?_
  refine matNorm_le_iff.mpr fun i j => ?_
  let g : ℝ → ℝ := fun t => (A t * (X t - Y t)) i j + ((A t - B t) * Y t) i j
  have hgc : Continuous g := by
    simp only [g, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]
    exact (((hA i 0).mul ((hXc 0 j).sub (hYc 0 j))).add
      ((hA i 1).mul ((hXc 1 j).sub (hYc 1 j)))).add
      ((((hA i 0).sub (hB i 0)).mul (hYc 0 j)).add (((hA i 1).sub (hB i 1)).mul (hYc 1 j)))
  have hftc : (X u - Y u) i j = ∫ t in (0 : ℝ)..u, g t := by
    have hd : ∀ t ∈ uIcc 0 u, HasDerivAt (fun s => X s i j - Y s i j) (g t) t := fun t _ =>
      ((hXd t i j).sub (hYd t i j)).congr_deriv
        (by simp [g, Matrix.mul_apply, Fin.sum_univ_two]; ring)
    simpa [hX0, hY0] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hgc.intervalIntegrable 0 u)).symm
  rw [hftc]
  refine (intervalIntegral.abs_integral_le_integral_abs hu.1).trans ?_
  have hmaj : ∫ t in (0 : ℝ)..u, |g t| ≤
      ∫ t in (0 : ℝ)..u, (2 * ε * Real.exp (2 * L * b) + 2 * L * matNorm (X t - Y t)) := by
    refine intervalIntegral.integral_mono_on hu.1 (hgc.abs.intervalIntegrable 0 u)
      ((continuous_const.add (hdc.const_mul (2 * L))).intervalIntegrable 0 u) fun t ht => ?_
    have htb : t ∈ Icc 0 b := ⟨ht.1, ht.2.trans hu.2⟩
    have h1 : |(A t * (X t - Y t)) i j| ≤ 2 * L * matNorm (X t - Y t) :=
      (abs_mul_entry_le _ _ i j).trans
        (by have := hAb t htb; have := matNorm_nonneg (X t - Y t); nlinarith)
    have h2 : |((A t - B t) * Y t) i j| ≤ 2 * ε * Real.exp (2 * L * b) :=
      (abs_mul_entry_le _ _ i j).trans (by
        have p1 := hAB t htb
        have p2 : matNorm (Y t) ≤ Real.exp (2 * L * b) :=
          (hYb t htb).trans (Real.exp_le_exp.mpr (by nlinarith [htb.2]))
        have p3 := matNorm_nonneg (Y t); nlinarith)
    exact (abs_add_le _ _).trans (by linarith)
  refine hmaj.trans ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((hdc.const_mul (2 * L)).intervalIntegrable 0 u),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
  have : (u - 0) * (2 * ε * Real.exp (2 * L * b)) ≤ a0 := by
    rw [sub_zero]; dsimp [a0]
    have hm := mul_le_mul_of_nonneg_right hu.2
      (show 0 ≤ 2 * ε * Real.exp (2 * L * b) by positivity)
    linarith
  linarith

private lemma ode2_unique {A X Y : ℝ → Mat2} (hA : ∀ i j, Continuous fun t => A t i j)
    (hX0 : X 0 = 1) (hY0 : Y 0 = 1)
    (hXd : ∀ u i j, HasDerivAt (fun t => X t i j) ((A u * X u) i j) u)
    (hYd : ∀ u i j, HasDerivAt (fun t => Y t i j) ((A u * Y u) i j) u) :
    ∀ u, X u = Y u := by
  have hpos : ∀ (B Z W : ℝ → Mat2), (∀ i j, Continuous fun t => B t i j) →
      Z 0 = 1 → W 0 = 1 →
      (∀ u i j, HasDerivAt (fun t => Z t i j) ((B u * Z u) i j) u) →
      (∀ u i j, HasDerivAt (fun t => W t i j) ((B u * W u) i j) u) →
      ∀ u : ℝ, 0 ≤ u → Z u = W u := by
    intro B Z W hB hZ0 hW0 hZd hWd u hu
    have hBn : Continuous fun t => matNorm (B t) :=
      ((hB 0 0).abs.max (hB 0 1).abs).max ((hB 1 0).abs.max (hB 1 1).abs)
    obtain ⟨t0, -, ht0⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu) hBn.continuousOn
    have h0 := ode2_diff hu (matNorm_nonneg (B t0)) le_rfl hB hB hZ0 hW0 hZd hWd
      (fun t ht => ht0 ht) (fun t ht => ht0 ht)
      (fun _ _ => matNorm_le_iff.mpr fun _ _ => by simp) u ⟨hu, le_rfl⟩
    simp only [mul_zero, zero_mul] at h0
    ext i j; exact sub_eq_zero.mp (abs_nonpos_iff.mp ((abs_le_matNorm _ i j).trans h0))
  intro u
  rcases le_total 0 u with hu | hu
  · exact hpos A X Y hA hX0 hY0 hXd hYd u hu
  · let B : ℝ → Mat2 := fun t => -A (-t)
    let Z : ℝ → Mat2 := fun t => X (-t)
    let W : ℝ → Mat2 := fun t => Y (-t)
    have hZ : ∀ t i j, HasDerivAt (fun s => Z s i j) ((B t * Z t) i j) t := fun t i j =>
      ((hXd (-t) i j).comp t (hasDerivAt_neg t)).congr_deriv
        (by simp [B, Z, Matrix.mul_apply, Fin.sum_univ_two])
    have hW : ∀ t i j, HasDerivAt (fun s => W s i j) ((B t * W t) i j) t := fun t i j =>
      ((hYd (-t) i j).comp t (hasDerivAt_neg t)).congr_deriv
        (by simp [B, W, Matrix.mul_apply, Fin.sum_univ_two])
    simpa [Z, W] using hpos B Z W
      (fun i j => ((hA i j).comp continuous_neg).neg)
      (by simp [Z, hX0]) (by simp [W, hY0]) hZ hW (-u) (by linarith)

private lemma ode2_floquet {A X : ℝ → Mat2} (hA : ∀ i j, Continuous fun t => A t i j)
    (hper : ∀ u, A (u + π) = A u) (hX0 : X 0 = 1)
    (hXd : ∀ u i j, HasDerivAt (fun t => X t i j) ((A u * X u) i j) u)
    (hdet : (X π).det = 1) (u : ℝ) : X (u + π) = X u * X π := by
  let Z : ℝ → Mat2 := fun t => X (t + π) * adj2 (X π)
  have hZ0 : Z 0 = 1 := by simp [Z, mul_adj2_eq_one hdet]
  have hZd : ∀ t i j, HasDerivAt (fun s => Z s i j) ((A t * Z t) i j) t := by
    intro t i j
    have h1 : ∀ k, HasDerivAt (fun s => X (s + π) i k) ((A t * X (t + π)) i k) t := fun k => by
      have hc := HasDerivAt.comp t (hXd (t + π) i k) ((hasDerivAt_id t).add_const π)
      simpa only [Function.comp_def, id_eq, hper t, mul_one] using hc
    have heq : (fun s => Z s i j) =
        fun s => X (s + π) i 0 * adj2 (X π) 0 j + X (s + π) i 1 * adj2 (X π) 1 j := by
      ext s; simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    refine (((h1 0).mul_const _).add ((h1 1).mul_const _)).congr_deriv ?_
    simp [Z, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have heq := ode2_unique hA hZ0 hX0 hZd hXd u
  calc X (u + π) = Z u * X π := by simp [Z, Matrix.mul_assoc, adj2_mul_eq_one hdet]
    _ = X u * X π := by rw [heq]

private lemma ode2_duhamel {A B X Y : ℝ → Mat2}
    (hA : ∀ i j, Continuous fun t => A t i j) (hB : ∀ i j, Continuous fun t => B t i j)
    (htrB : ∀ u, (B u).trace = 0) (hX0 : X 0 = 1) (_hY0 : Y 0 = 1)
    (hXd : ∀ u i j, HasDerivAt (fun t => X t i j) ((A u * X u) i j) u)
    (hYd : ∀ u i j, HasDerivAt (fun t => Y t i j) ((B u * Y u) i j) u)
    (_hdetY : ∀ u, (Y u).det = 1) (i j : Fin 2) :
    (adj2 (Y π) * X π - 1) i j =
      ∫ u in (0 : ℝ)..π, (adj2 (Y u) * (A u - B u) * X u) i j := by
  have hXc : ∀ a b, Continuous fun t => X t a b := fun a b =>
    continuous_iff_continuousAt.mpr fun t => (hXd t a b).continuousAt
  have hYc : ∀ a b, Continuous fun t => Y t a b := fun a b =>
    continuous_iff_continuousAt.mpr fun t => (hYd t a b).continuousAt
  have hadj_d : ∀ u a b, HasDerivAt (fun t => adj2 (Y t) a b) (-(adj2 (Y u) * B u) a b) u := by
    intro u a b
    have ht := htrB u; simp only [Matrix.trace_fin_two] at ht
    fin_cases a <;> fin_cases b
    · exact (hYd u 1 1).congr_deriv (by
        simp [adj2, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination Y u 1 1 * ht)
    · exact (hYd u 0 1).neg.congr_deriv (by
        simp [adj2, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination -Y u 0 1 * ht)
    · exact (hYd u 1 0).neg.congr_deriv (by
        simp [adj2, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination -Y u 1 0 * ht)
    · exact (hYd u 0 0).congr_deriv (by
        simp [adj2, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination Y u 0 0 * ht)
  have hWd : ∀ u ∈ uIcc 0 π, HasDerivAt (fun t => (adj2 (Y t) * X t) i j)
      ((adj2 (Y u) * (A u - B u) * X u) i j) u := by
    intro u _
    have heq : (fun t => (adj2 (Y t) * X t) i j) =
        fun t => adj2 (Y t) i 0 * X t 0 j + adj2 (Y t) i 1 * X t 1 j := by
      ext t; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    refine (((hadj_d u i 0).mul (hXd u 0 j)).add ((hadj_d u i 1).mul (hXd u 1 j))).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hcont : Continuous fun u => (adj2 (Y u) * (A u - B u) * X u) i j := by
    have hadjc : ∀ a b, Continuous fun t => adj2 (Y t) a b := by
      intro a b; fin_cases a <;> fin_cases b
      · exact hYc 1 1
      · exact (hYc 0 1).neg
      · exact (hYc 1 0).neg
      · exact hYc 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hWd (hcont.intervalIntegrable 0 π)]
  have h0 : adj2 (Y 0) * X 0 = 1 := by
    rw [hX0, Matrix.mul_one, _hY0]; ext a b; fin_cases a <;> fin_cases b <;> simp [adj2]
  simp [h0]

lemma abs_sub_le_add (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa using abs_sub_le x 0 y

lemma periodic_pi_integral {f : ℝ → ℝ} (hf : ∀ u, f (u + π) = f u)
    (hint : ∀ a b, IntervalIntegrable f volume a b) (a : ℝ) :
    ∫ u in a..(a + π), f u = ∫ u in (0 : ℝ)..π, f u := by
  have hsh : ∫ u in π..(a + π), f u = ∫ u in (0 : ℝ)..a, f u := by
    have h1 := intervalIntegral.integral_comp_add_right f π (a := 0) (b := a)
    rw [zero_add] at h1; rw [← h1]
    exact intervalIntegral.integral_congr fun u _ => hf u
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a π) (hint π (a + π)), hsh,
    add_comm, intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a π)]

private lemma sinh_pos_real {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq, Real.exp_neg]
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have h2 : 0 < Real.exp x := Real.exp_pos x
  nlinarith [mul_inv_cancel₀ h2.ne']

private lemma hasDerivAt_cosh_real (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have heq : Real.cosh = fun t => (Real.exp t + Real.exp (-t)) / 2 := by
    ext t; exact Real.cosh_eq t
  rw [heq, Real.sinh_eq]
  exact (((Real.hasDerivAt_exp x).add
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2).congr_deriv (by ring)

private noncomputable def riccatiMat (c : ℝ → ℝ) (l u : ℝ) : Mat2 :=
  !![-c u / l ^ 2, 1 - (l ^ 2)⁻¹; c u ^ 2 / l ^ 2 - 1, c u / l ^ 2]

/-- Connectedness continuation of the positive Floquet eigenvector from `l = 1` to `l = ls`. -/
private lemma riccati_clopen_finish {c : ℝ → ℝ} {S1 ls a b : ℝ}
    (_hper : ∀ u, c (u + π) = c u) (hc : Continuous c)
    (hS1_def : S1 = ∫ u in (0 : ℝ)..π, c u) (hS1 : 0 < S1)
    (hq_lt_c : ∀ (ls : ℝ) (q q' : ℝ → ℝ), 0 < ls → (∀ u, q (u + π) = q u) →
      (∀ u, HasDerivAt q (q' u) u) → (∫ u in (0 : ℝ)..π, q u = 0) →
      (∀ u, q' u = 1 + q u ^ 2 - (c u - q u) ^ 2 / ls ^ 2) → ∀ u, q u < c u)
    (X : ℝ → ℝ → Mat2) (hX0 : ∀ l, X l 0 = 1)
    (hXd : ∀ l u i j, HasDerivAt (fun t => X l t i j) ((riccatiMat c l u * X l u) i j) u)
    (hXdet : ∀ l u, (X l u).det = 1) (hXfloq : ∀ l u, X l (u + π) = X l u * X l π)
    (hX_joint : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => X p.1 p.2 i j) (Ioi 0 ×ˢ Icc 0 π))
    (Eu Ju : ℝ → ℝ) (hEu_def : ∀ u, Eu u = Real.exp (∫ t in (0 : ℝ)..u, c t))
    (hX1 : ∀ u, X 1 u = !![(Eu u)⁻¹, 0; Eu u * Ju u, Eu u])
    (hden_pos : 0 < 1 - Real.exp (-2 * S1))
    (ha_pos : 0 < a) (hls_ne1 : ls ≠ 1) (h1_ab : (1 : ℝ) ∈ Icc a b) (hls_ab : ls ∈ Icc a b)
    (hDls : (X ls π).trace - 2 * Real.cosh (S1 / ls ^ 2) = 0)
    (hDab : ∀ l ∈ Icc a b, 0 ≤ (X l π).trace - 2 * Real.cosh (S1 / l ^ 2)) :
    ∃ (ls0 : ℝ) (q q' : ℝ → ℝ), 0 < ls0 ∧ (∀ u, q (u + π) = q u) ∧
      (∀ u, HasDerivAt q (q' u) u) ∧ Continuous q' ∧
      (∫ u in (0 : ℝ)..π, q u = 0) ∧ (∀ u, q u < c u) ∧
      (∀ u, q' u = 1 + q u ^ 2 - (c u - q u) ^ 2 / ls0 ^ 2) := by
  let Delta : ℝ → ℝ := fun l => (X l π).trace - 2 * Real.cosh (S1 / l ^ 2)
  have hEu_pi : Eu π = Real.exp S1 := by rw [hEu_def π, hS1_def]
  have hEu_pos : ∀ u, 0 < Eu u := fun u => by rw [hEu_def u]; exact Real.exp_pos _
  have htr_gt2 : ∀ l ∈ Icc a b, 2 < (X l π).trace := fun l hl => by
    have hpos_s : 0 < S1 / l ^ 2 := div_pos hS1 (sq_pos_of_pos (lt_of_lt_of_le ha_pos hl.1))
    have he1 : 1 < Real.exp (S1 / l ^ 2) := Real.one_lt_exp_iff.mpr hpos_s
    have hep : 0 < Real.exp (S1 / l ^ 2) := Real.exp_pos _
    have hch : 1 < Real.cosh (S1 / l ^ 2) := by
      rw [Real.cosh_eq, Real.exp_neg]
      nlinarith [mul_inv_cancel₀ hep.ne', sq_pos_of_pos (sub_pos.mpr he1)]
    linarith [hDab l hl]
  let muM : ℝ → ℝ := fun l => ((X l π).trace - √((X l π).trace ^ 2 - 4)) / 2
  let muP : ℝ → ℝ := fun l => ((X l π).trace + √((X l π).trace ^ 2 - 4)) / 2
  have hmu_props : ∀ l ∈ Icc a b, 0 < muM l ∧ muM l < muP l ∧
      ∀ w : Fin 2 → ℝ, X l π *ᵥ ((X l π - muP l • (1 : Mat2)) *ᵥ w) =
        muM l • ((X l π - muP l • (1 : Mat2)) *ᵥ w) := by
    intro l hl
    have ht := htr_gt2 l hl
    have hdisc : 0 < (X l π).trace ^ 2 - 4 := by nlinarith
    have hsq : √((X l π).trace ^ 2 - 4) ^ 2 = (X l π).trace ^ 2 - 4 := Real.sq_sqrt hdisc.le
    have hlt_tr : √((X l π).trace ^ 2 - 4) < (X l π).trace := by
      nlinarith [Real.sqrt_nonneg ((X l π).trace ^ 2 - 4)]
    have hsum : muM l + muP l = (X l π).trace := by dsimp [muM, muP]; ring
    have hprod : muM l * muP l = 1 := by dsimp [muM, muP]; nlinarith
    refine ⟨by dsimp [muM]; linarith, by dsimp [muM, muP]; linarith [Real.sqrt_pos.mpr hdisc],
      fun w => ?_⟩
    have hch : (X l π - muM l • (1 : Mat2)) * (X l π - muP l • (1 : Mat2)) = 0 := by
      have hdet1 := hXdet l π; rw [Matrix.det_fin_two] at hdet1
      rw [Matrix.trace_fin_two] at hsum
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -X l π 0 0 * hsum + hprod - hdet1
      · linear_combination -X l π 0 1 * hsum
      · linear_combination -X l π 1 0 * hsum
      · linear_combination -X l π 1 1 * hsum + hprod - hdet1
    have h0 : ((X l π - muM l • (1 : Mat2)) * (X l π - muP l • (1 : Mat2))) *ᵥ w = 0 := by
      rw [hch, Matrix.zero_mulVec]
    rwa [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at h0
  have htr_c_ab : ContinuousOn (fun l : ℝ => (X l π).trace) (Icc a b) := by
    simp only [Matrix.trace_fin_two]
    have hsub : ∀ l ∈ Icc a b, (l, π) ∈ Ioi (0 : ℝ) ×ˢ Icc 0 π :=
      fun _ hl => ⟨lt_of_lt_of_le ha_pos hl.1, ⟨Real.pi_pos.le, le_rfl⟩⟩
    exact ((hX_joint 0 0).comp (continuousOn_id.prodMk continuousOn_const) hsub).add
      ((hX_joint 1 1).comp (continuousOn_id.prodMk continuousOn_const) hsub)
  have hmuM_c : ContinuousOn muM (Icc a b) :=
    (htr_c_ab.sub ((htr_c_ab.pow 2).sub continuousOn_const).sqrt).div_const 2
  have hmuP_c : ContinuousOn muP (Icc a b) :=
    (htr_c_ab.add ((htr_c_ab.pow 2).sub continuousOn_const).sqrt).div_const 2
  -- Clopen argument on `[a, b]` for positivity of the first component `y_l(u)` on `[0, π]`.
  let U0 : Set ℝ := {l ∈ Icc a b | ∃ v : Fin 2 → ℝ,
    X l π *ᵥ v = muM l • v ∧ ∀ u ∈ Icc 0 π, 0 < (X l u *ᵥ v) 0}
  have h1_U0 : (1 : ℝ) ∈ U0 := by
    refine ⟨h1_ab, ![1, -Ju π / (1 - Real.exp (-2 * S1))], ?_, ?_⟩
    · have hmu1 : muM 1 = Real.exp (-S1) := by
        dsimp [muM]; rw [hX1 π]
        simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hEu_pi]
        change ((Real.exp S1)⁻¹ + Real.exp S1 -
          √(((Real.exp S1)⁻¹ + Real.exp S1) ^ 2 - 4)) / 2 = _
        have h1 : 1 < Real.exp S1 := Real.one_lt_exp_iff.mpr hS1
        have hpos : 0 < Real.exp S1 - (Real.exp S1)⁻¹ := by
          linarith [inv_lt_one_of_one_lt₀ h1]
        have hsq : ((Real.exp S1)⁻¹ + Real.exp S1) ^ 2 - 4 =
            (Real.exp S1 - (Real.exp S1)⁻¹) ^ 2 := by
          have := Real.exp_ne_zero S1; field_simp; ring
        rw [hsq, Real.sqrt_sq hpos.le, Real.exp_neg]; ring
      rw [hX1 π, hmu1]
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hEu_pi, Real.exp_neg]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          hEu_pi, mul_one]
        have hd0 := hden_pos.ne'
        have hex : Real.exp S1 * Real.exp (-2 * S1) = Real.exp (-S1) := by
          rw [← Real.exp_add]; congr 1; ring
        generalize he1 : Real.exp S1 = e1 at hex ⊢
        generalize he2 : Real.exp (-2 * S1) = e2 at hex hd0 ⊢
        generalize hem : Real.exp (-S1) = em at hex ⊢
        field_simp [hd0]; linear_combination -Ju π * hex
    · intro u _; rw [hX1 u]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using inv_pos.mpr (hEu_pos u)
  have hU0_open : ∀ l0 ∈ U0, ∃ δ > 0, ∀ l ∈ Icc a b, |l - l0| < δ → l ∈ U0 := by
    clear hEu_pos htr_gt2 htr_c_ab; intro l0 ⟨hl0, v0, hv0_eig, hv0_pos⟩
    have hdiff_ne : muM l0 - muP l0 ≠ 0 := sub_ne_zero.mpr (hmu_props l0 hl0).2.1.ne
    let vf : ℝ → Fin 2 → ℝ := fun l =>
      (muM l0 - muP l0)⁻¹ • ((X l π - muP l • (1 : Mat2)) *ᵥ v0)
    have hvf0 : vf l0 = v0 := by
      dsimp [vf]; rw [Matrix.sub_mulVec, hv0_eig, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← sub_smul, smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul]
    let F : ℝ × ℝ → ℝ := fun p => (X p.1 p.2 *ᵥ vf p.1) 0
    have hFc : ContinuousOn F (Icc a b ×ˢ Icc 0 π) := by
      have hvfc : ∀ k : Fin 2, ContinuousOn (fun l => vf l k) (Icc a b) := by
        intro k
        have hsub : ∀ l ∈ Icc a b, (l, π) ∈ Ioi (0 : ℝ) ×ˢ Icc 0 π :=
          fun _ hl => ⟨lt_of_lt_of_le ha_pos hl.1, ⟨Real.pi_pos.le, le_rfl⟩⟩
        have hX0k := (hX_joint k 0).comp (continuousOn_id.prodMk continuousOn_const) hsub
        have hX1k := (hX_joint k 1).comp (continuousOn_id.prodMk continuousOn_const) hsub
        simp only [vf, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.sub_apply, Matrix.smul_apply]
        exact continuousOn_const.mul
          (((hX0k.sub (hmuP_c.mul continuousOn_const)).mul continuousOn_const).add
           ((hX1k.sub (hmuP_c.mul continuousOn_const)).mul continuousOn_const))
      have hsub2 : Icc a b ×ˢ Icc 0 π ⊆ Ioi (0 : ℝ) ×ˢ Icc 0 π :=
        fun p hp => ⟨lt_of_lt_of_le ha_pos hp.1.1, hp.2⟩
      simp only [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (((hX_joint 0 0).mono hsub2).mul ((hvfc 0).comp continuousOn_fst fun _ h => h.1)).add
        (((hX_joint 0 1).mono hsub2).mul ((hvfc 1).comp continuousOn_fst fun _ h => h.1))
    have hc0 : Continuous fun u => (X l0 u *ᵥ v0) 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((continuous_iff_continuousAt.mpr fun u => (hXd l0 u 0 0).continuousAt).mul
        continuous_const).add
        ((continuous_iff_continuousAt.mpr fun u => (hXd l0 u 0 1).continuousAt).mul
        continuous_const)
    obtain ⟨u_m, hu_m, hmin⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr Real.pi_pos.le) hc0.continuousOn
    let m0 : ℝ := (X l0 u_m *ᵥ v0) 0
    have hm0 : 0 < m0 := hv0_pos u_m hu_m
    obtain ⟨δ, hδ, hδs⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hFc)
      (m0 / 2) (half_pos hm0)
    refine ⟨δ, hδ, fun l hl hdl => ⟨hl, vf l, ?_, ?_⟩⟩
    · dsimp [vf]; rw [Matrix.mulVec_smul, (hmu_props l hl).2.2 v0, smul_comm]
    · intro u hu
      have hd' : |F (l, u) - F (l0, u)| < m0 / 2 :=
        hδs (l, u) ⟨hl, hu⟩ (l0, u) ⟨hl0, hu⟩ (by simp [Prod.dist_eq, Real.dist_eq, hdl])
      have hF0 : m0 ≤ F (l0, u) := by dsimp [F]; rw [hvf0]; exact hmin hu
      have := (abs_lt.mp hd').1; dsimp [F] at this; linarith
  have hU0_closed : IsClosed U0 := by
    refine isSeqClosed_iff_isClosed.mp fun ln l0 hln hlim => ?_
    have hl0 : l0 ∈ Icc a b :=
      isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun n => (hln n).1)
    by_cases hl01 : l0 = 1
    · rwa [hl01]
    choose vn hvn_eig hvn_pos using fun n => (hln n).2
    let rn : ℕ → ℝ := fun n => √(vn n 0 ^ 2 + vn n 1 ^ 2)
    have hrn_pos : ∀ n, 0 < rn n := fun n => by
      have : 0 < vn n 0 := by simpa [hX0 (ln n)] using hvn_pos n 0 ⟨le_rfl, Real.pi_pos.le⟩
      dsimp [rn]; positivity
    let wn : ℕ → ℝ × ℝ := fun n => (vn n 0 / rn n, vn n 1 / rn n)
    have hwn_sq : ∀ n, (wn n).1 ^ 2 + (wn n).2 ^ 2 = 1 := fun n => by
      dsimp [wn, rn]
      have h0 : 0 < vn n 0 ^ 2 + vn n 1 ^ 2 := by
        have : 0 < vn n 0 := by simpa [hX0 (ln n)] using hvn_pos n 0 ⟨le_rfl, Real.pi_pos.le⟩
        positivity
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt h0.le, div_self h0.ne']
    have hwn_mem : ∀ n, wn n ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun n =>
      ⟨abs_le.mp (by nlinarith [hwn_sq n, sq_abs (wn n).1, sq_nonneg (wn n).2]),
       abs_le.mp (by nlinarith [hwn_sq n, sq_abs (wn n).2, sq_nonneg (wn n).1])⟩
    obtain ⟨w0p, -, φ, hφ, hw0⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hwn_mem
    let w0 : Fin 2 → ℝ := ![w0p.1, w0p.2]
    have hw0_sq : w0 0 ^ 2 + w0 1 ^ 2 = 1 := by
      have ht : Tendsto (fun k => (wn (φ k)).1 ^ 2 + (wn (φ k)).2 ^ 2) atTop
          (𝓝 (w0p.1 ^ 2 + w0p.2 ^ 2)) :=
        (((continuous_fst.tendsto w0p).comp hw0).pow 2).add
        (((continuous_snd.tendsto w0p).comp hw0).pow 2)
      exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun k => (hwn_sq (φ k)).symm)
    have hlnφ : Tendsto (fun k => ln (φ k)) atTop (𝓝 l0) := hlim.comp hφ.tendsto_atTop
    have hXlim : ∀ u ∈ Icc 0 π, ∀ i j,
        Tendsto (fun k => X (ln (φ k)) u i j) atTop (𝓝 (X l0 u i j)) := fun u hu i j =>
      ((hX_joint i j).continuousWithinAt ⟨lt_of_lt_of_le ha_pos hl0.1, hu⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hlnφ.prodMk_nhds tendsto_const_nhds)
          (Eventually.of_forall fun k => ⟨lt_of_lt_of_le ha_pos (hln (φ k)).1.1, hu⟩))
    have hw0_eig : X l0 π *ᵥ w0 = muM l0 • w0 := by
      have hmul_eq : ∀ k (i : Fin 2),
          X (ln (φ k)) π i 0 * (wn (φ k)).1 + X (ln (φ k)) π i 1 * (wn (φ k)).2 =
            muM (ln (φ k)) * (if i = 0 then (wn (φ k)).1 else (wn (φ k)).2) := by
        intro k i
        have := congr_arg (fun f : Fin 2 → ℝ => f i / rn (φ k)) (hvn_eig (φ k))
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          wn] at this ⊢
        have hr := (hrn_pos (φ k)).ne'
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte] at this ⊢
          rw [show X (ln (φ k)) π 0 0 * (vn (φ k) 0 / rn (φ k)) +
              X (ln (φ k)) π 0 1 * (vn (φ k) 1 / rn (φ k)) =
              (X (ln (φ k)) π 0 0 * vn (φ k) 0 +
                X (ln (φ k)) π 0 1 * vn (φ k) 1) / rn (φ k) by ring,
            this, mul_div_assoc]
        · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte] at this ⊢
          rw [show X (ln (φ k)) π 1 0 * (vn (φ k) 0 / rn (φ k)) +
              X (ln (φ k)) π 1 1 * (vn (φ k) 1 / rn (φ k)) =
              (X (ln (φ k)) π 1 0 * vn (φ k) 0 +
                X (ln (φ k)) π 1 1 * vn (φ k) 1) / rn (φ k) by ring,
            this, mul_div_assoc]
      have hmu_t : Tendsto (fun k => muM (ln (φ k))) atTop (𝓝 (muM l0)) :=
        (hmuM_c.continuousWithinAt hl0).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hlnφ (Eventually.of_forall fun k => (hln (φ k)).1))
      have hπ : π ∈ Icc (0 : ℝ) π := ⟨Real.pi_pos.le, le_rfl⟩
      ext i
      have hlhs := ((hXlim π hπ i 0).mul ((continuous_fst.tendsto w0p).comp hw0)).add
        ((hXlim π hπ i 1).mul ((continuous_snd.tendsto w0p).comp hw0))
      fin_cases i
      · have hrhs := hmu_t.mul ((continuous_fst.tendsto w0p).comp hw0)
        have heq := tendsto_nhds_unique (hlhs.congr fun k => by simpa using hmul_eq k 0) hrhs
        simpa [w0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using heq
      · have hrhs := hmu_t.mul ((continuous_snd.tendsto w0p).comp hw0)
        have heq := tendsto_nhds_unique (hlhs.congr fun k => by simpa using hmul_eq k 1) hrhs
        simpa [w0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using heq
    let y : ℝ → ℝ := fun u => (X l0 u *ᵥ w0) 0
    let p : ℝ → ℝ := fun u => (X l0 u *ᵥ w0) 1
    have hy_nn : ∀ u ∈ Icc 0 π, 0 ≤ y u := by
      intro u hu
      have ht := ((hXlim u hu 0 0).mul ((continuous_fst.tendsto w0p).comp hw0)).add
        ((hXlim u hu 0 1).mul ((continuous_snd.tendsto w0p).comp hw0))
      dsimp only [Function.comp_def] at ht
      simp only [y, w0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ge_of_tendsto ht (Eventually.of_forall fun k => ?_)
      have hp0 := div_pos (hvn_pos (φ k) u hu) (hrn_pos (φ k))
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hp0
      dsimp only [wn]; rw [show X (ln (φ k)) u 0 0 * (vn (φ k) 0 / rn (φ k)) +
        X (ln (φ k)) u 0 1 * (vn (φ k) 1 / rn (φ k)) =
        (X (ln (φ k)) u 0 0 * vn (φ k) 0 + X (ln (φ k)) u 0 1 * vn (φ k) 1) / rn (φ k) by ring]
      exact hp0.le
    have hyd : ∀ u, HasDerivAt y (-c u / l0 ^ 2 * y u + (1 - (l0 ^ 2)⁻¹) * p u) u := by
      intro u
      have heq : y = fun t => X l0 t 0 0 * w0 0 + X l0 t 0 1 * w0 1 := by
        ext t; simp [y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]
      refine (((hXd l0 u 0 0).mul_const _).add ((hXd l0 u 0 1).mul_const _)).congr_deriv ?_
      dsimp only [y, p]
      simp [riccatiMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hcoeff_ne : 1 - (l0 ^ 2)⁻¹ ≠ 0 := by
      have hl0_pos : 0 < l0 := lt_of_lt_of_le ha_pos hl0.1
      intro he
      rcases sq_eq_one_iff.mp (inv_eq_one.mp (show (l0 ^ 2)⁻¹ = 1 by linarith)) with h1 | h1
      · exact hl01 h1
      · linarith
    have hp_ne : ∀ u, y u = 0 → p u ≠ 0 := by
      intro u hy0 hp0
      have hv : X l0 u *ᵥ w0 = 0 := by
        ext i; fin_cases i
        · exact hy0
        · exact hp0
      have hwz : w0 = 0 := by
        calc w0 = (adj2 (X l0 u) * X l0 u) *ᵥ w0 := by
              rw [adj2_mul_eq_one (hXdet l0 u), Matrix.one_mulVec]
          _ = adj2 (X l0 u) *ᵥ (X l0 u *ᵥ w0) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hv, Matrix.mulVec_zero]
      simp [hwz] at hw0_sq
    refine ⟨hl0, w0, hw0_eig, fun u hu => lt_of_le_of_ne (hy_nn u hu) fun hy0 => ?_⟩
    have hy0' : y u = 0 := hy0.symm
    by_cases hint : u ∈ Ioo 0 π
    · have hmin : IsLocalMin y u :=
        Filter.eventually_of_mem (Icc_mem_nhds hint.1 hint.2) fun t ht => by
          rw [hy0']; exact hy_nn t ht
      have h0 := hmin.hasDerivAt_eq_zero (hyd u)
      rw [hy0', mul_zero, zero_add] at h0
      exact mul_ne_zero hcoeff_ne (hp_ne u hy0') h0
    · have hy_pi : y π = muM l0 * y 0 := by
        simpa [y, hX0 l0] using congr_arg (fun f : Fin 2 → ℝ => f 0) hw0_eig
      have hp_pi : p π = muM l0 * p 0 := by
        simpa [p, hX0 l0] using congr_arg (fun f : Fin 2 → ℝ => f 1) hw0_eig
      have hmu_pos : 0 < muM l0 := (hmu_props l0 hl0).1
      have hy00 : y 0 = 0 := by
        rcases eq_or_lt_of_le hu.1 with rfl | hgt
        · exact hy0'
        · rcases eq_or_lt_of_le hu.2 with rfl | hlt
          · rw [hy0'] at hy_pi; exact (mul_eq_zero.mp hy_pi.symm).resolve_left hmu_pos.ne'
          · exact absurd ⟨hgt, hlt⟩ hint
      have hyπ0 : y π = 0 := by rw [hy_pi, hy00, mul_zero]
      have hseq0 : Tendsto (fun n : ℕ => π * ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul π
      have hseq_pos : ∀ n : ℕ, 0 < π * ((n : ℝ) + 2)⁻¹ ∧ π * ((n : ℝ) + 2)⁻¹ < π := fun n =>
        ⟨by positivity, by
          rw [← div_eq_mul_inv]
          exact div_lt_self Real.pi_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
      have hd0_nn : 0 ≤ (1 - (l0 ^ 2)⁻¹) * p 0 := by
        have hd0 := hyd 0; rw [hy00, mul_zero, zero_add] at hd0
        have ht : Tendsto (fun n : ℕ => π * ((n : ℝ) + 2)⁻¹) atTop (𝓝[{(0 : ℝ)}ᶜ] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq0
            (Eventually.of_forall fun n => (hseq_pos n).1.ne')
        refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd0).comp ht)
          (Eventually.of_forall fun n => ?_)
        change 0 ≤ slope y 0 (π * ((n : ℝ) + 2)⁻¹)
        rw [slope_def_field, hy00, sub_zero, sub_zero]
        exact div_nonneg (hy_nn _ ⟨(hseq_pos n).1.le, (hseq_pos n).2.le⟩) (hseq_pos n).1.le
      have hdπ_np : (1 - (l0 ^ 2)⁻¹) * p π ≤ 0 := by
        have hdπ := hyd π; rw [hyπ0, mul_zero, zero_add] at hdπ
        have ht : Tendsto (fun n : ℕ => π - π * ((n : ℝ) + 2)⁻¹) atTop (𝓝[{π}ᶜ] π) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using tendsto_const_nhds.sub hseq0)
            (Eventually.of_forall fun n =>
              show π - π * ((n : ℝ) + 2)⁻¹ ≠ π by linarith [(hseq_pos n).1])
        refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hdπ).comp ht)
          (Eventually.of_forall fun n => ?_)
        change slope y π (π - π * ((n : ℝ) + 2)⁻¹) ≤ 0
        rw [slope_def_field, hyπ0, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos
          (hy_nn _ ⟨by linarith [(hseq_pos n).2], by linarith [(hseq_pos n).1]⟩)
          (by linarith [(hseq_pos n).1])
      have hd0_pos : 0 < (1 - (l0 ^ 2)⁻¹) * p 0 :=
        lt_of_le_of_ne hd0_nn (mul_ne_zero hcoeff_ne (hp_ne 0 hy00)).symm
      rw [hp_pi, show (1 - (l0 ^ 2)⁻¹) * (muM l0 * p 0) =
        muM l0 * ((1 - (l0 ^ 2)⁻¹) * p 0) by ring] at hdπ_np
      linarith [mul_pos hmu_pos hd0_pos]
  have hls_U0 : ls ∈ U0 := by
    clear hEu_pos htr_gt2 hmu_props htr_c_ab hmuM_c; let V : Set ℝ := ⋃ (l0 : ℝ) (hl0 : l0 ∈ U0),
      Metric.ball l0 (Classical.choose (hU0_open l0 hl0))
    have hVo : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hUV : Icc a b ∩ V = U0 := by
      ext l; constructor
      · intro ⟨hl, hV⟩
        rw [mem_iUnion₂] at hV
        obtain ⟨l0, hl0, hball⟩ := hV
        exact (Classical.choose_spec (hU0_open l0 hl0)).2 l hl
          (by simpa [Real.dist_eq] using Metric.mem_ball.mp hball)
      · intro hl
        exact ⟨hl.1, mem_iUnion₂.mpr
          ⟨l, hl, Metric.mem_ball_self (Classical.choose_spec (hU0_open l hl)).1⟩⟩
    -- Connectedness: if `Icc a b \ U0` were nonempty, `Icc a b` would split into disjoint opens.
    by_contra hnot
    have hdisj := isPreconnected_Icc (a := a) (b := b) V U0ᶜ hVo hU0_closed.isOpen_compl
      (fun l _ => by classical exact if h : l ∈ U0 then Or.inl ((hUV ▸ h).2) else Or.inr h)
      ⟨1, h1_ab, (show (1 : ℝ) ∈ Icc a b ∩ V from hUV.symm ▸ h1_U0).2⟩
      ⟨ls, hls_ab, hnot⟩
    obtain ⟨l, hl, hlV, hlc⟩ := hdisj
    exact hlc (by rw [← hUV]; exact ⟨hl, hlV⟩)
  obtain ⟨_, vs, hvs_eig, hvs_pos⟩ := hls_U0
  have hls_pos : 0 < ls := lt_of_lt_of_le ha_pos hls_ab.1
  have hmu_ls : muM ls = Real.exp (-(S1 / ls ^ 2)) := by
    have htr_ls : (X ls π).trace = 2 * Real.cosh (S1 / ls ^ 2) := by
      linarith
    have hs_pos : 0 < S1 / ls ^ 2 := div_pos hS1 (sq_pos_of_pos hls_pos)
    dsimp [muM]; rw [htr_ls]
    have hsq : (2 * Real.cosh (S1 / ls ^ 2)) ^ 2 - 4 = (2 * Real.sinh (S1 / ls ^ 2)) ^ 2 := by
      linear_combination 4 * Real.cosh_sq_sub_sinh_sq (S1 / ls ^ 2)
    rw [hsq, Real.sqrt_sq (by have := sinh_pos_real hs_pos; positivity),
      Real.cosh_eq, Real.sinh_eq]; ring
  let ys : ℝ → ℝ := fun u => (X ls u *ᵥ vs) 0
  let ps : ℝ → ℝ := fun u => (X ls u *ᵥ vs) 1
  have hys_per : ∀ u, ys (u + π) = muM ls * ys u := fun u => by
    dsimp [ys]; rw [hXfloq ls u, ← Matrix.mulVec_mulVec, hvs_eig, Matrix.mulVec_smul]; rfl
  have hps_per : ∀ u, ps (u + π) = muM ls * ps u := fun u => by
    dsimp [ps]; rw [hXfloq ls u, ← Matrix.mulVec_mulVec, hvs_eig, Matrix.mulVec_smul]; rfl
  have hmu_ls_pos : 0 < muM ls := by rw [hmu_ls]; exact Real.exp_pos _
  have hys_pos : ∀ u, 0 < ys u := by
    have hshift : ∀ (k : ℤ) u, 0 < ys u → 0 < ys (u + k * π) := by
      intro k; induction k with
      | zero => intro u h; simpa using h
      | succ k ih =>
        intro u h
        rw [show u + ((k : ℤ) + 1 : ℤ) * π = u + (k : ℤ) * π + π by push_cast; ring, hys_per]
        exact mul_pos hmu_ls_pos (ih u h)
      | pred k ih =>
        intro u h
        have hns : (Int.negSucc k : ℤ) = -(k : ℤ) - 1 := by omega
        have hp := hys_per (u + (-(k : ℤ) - 1 : ℤ) * π)
        rw [show u + (-(k : ℤ) - 1 : ℤ) * π + π = u + (-(k : ℤ) : ℤ) * π by push_cast; ring] at hp
        have h0 : 0 < ys (u + (-(k : ℤ) : ℤ) * π) := by
          simpa only [Int.cast_neg, Int.cast_natCast] using ih u h
        rw [hp] at h0
        have hpos' := (mul_pos_iff_of_pos_left hmu_ls_pos).mp h0
        simpa only [← hns] using hpos'
    intro u
    let k : ℤ := ⌊u / π⌋
    have hu0 : u - k * π ∈ Icc 0 π :=
      ⟨by have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (u / π)); dsimp [k]; linarith,
       by have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (u / π)); dsimp [k]; linarith⟩
    simpa using hshift k (u - k * π) (hvs_pos _ hu0)
  have hys_d : ∀ u, HasDerivAt ys (-c u / ls ^ 2 * ys u + (1 - (ls ^ 2)⁻¹) * ps u) u := by
    clear hEu_pos htr_gt2 hmu_props htr_c_ab hmuM_c hmuP_c hU0_open hU0_closed; intro u
    have heq : ys = fun t => X ls t 0 0 * vs 0 + X ls t 0 1 * vs 1 := by
      ext t; simp [ys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    refine (((hXd ls u 0 0).mul_const _).add ((hXd ls u 0 1).mul_const _)).congr_deriv ?_
    dsimp only [ys, ps]
    simp [riccatiMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hps_d : ∀ u, HasDerivAt ps ((c u ^ 2 / ls ^ 2 - 1) * ys u + c u / ls ^ 2 * ps u) u := by
    clear hEu_pos htr_gt2 hmu_props htr_c_ab hmuM_c hmuP_c hU0_open hU0_closed; intro u
    have heq : ps = fun t => X ls t 1 0 * vs 0 + X ls t 1 1 * vs 1 := by
      ext t; simp [ps, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    refine (((hXd ls u 1 0).mul_const _).add ((hXd ls u 1 1).mul_const _)).congr_deriv ?_
    dsimp only [ys, ps]
    simp [riccatiMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  let q : ℝ → ℝ := fun u => -ps u / ys u
  let q' : ℝ → ℝ := fun u => 1 + q u ^ 2 - (c u - q u) ^ 2 / ls ^ 2
  have hq_per : ∀ u, q (u + π) = q u := fun u => by
    dsimp [q]; rw [hps_per, hys_per]; have := hmu_ls_pos.ne'; field_simp
  have hqd : ∀ u, HasDerivAt q (q' u) u := fun u => by
    refine ((hps_d u).neg.div (hys_d u) (hys_pos u).ne').congr_deriv ?_
    have := (hys_pos u).ne'; have := hls_pos.ne'
    dsimp [q', q]; field_simp; ring
  have hqc : Continuous q := continuous_iff_continuousAt.mpr fun u => (hqd u).continuousAt
  clear hps_per hps_d; have hq_int : ∫ u in (0 : ℝ)..π, q u = 0 := by
    clear hEu_pos htr_gt2 hmuM_c; have hlogd : ∀ u ∈ uIcc 0 π, HasDerivAt (fun t => Real.log (ys t))
        (-c u / ls ^ 2 - (1 - (ls ^ 2)⁻¹) * q u) u := fun u _ =>
      ((hys_d u).log (hys_pos u).ne').congr_deriv
        (by have := (hys_pos u).ne'; dsimp [q]; field_simp; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlogd
      (((hc.neg.div_const _).sub (hqc.const_mul _)).intervalIntegrable 0 π)
    have hrhs : Real.log (ys π) - Real.log (ys 0) = -(S1 / ls ^ 2) := by
      have := hys_per 0; rw [zero_add] at this
      rw [this, Real.log_mul hmu_ls_pos.ne' (hys_pos 0).ne', add_sub_cancel_right,
        hmu_ls, Real.log_exp]
    have hlhs : ∫ u in (0 : ℝ)..π, (-c u / ls ^ 2 - (1 - (ls ^ 2)⁻¹) * q u) =
        -(S1 / ls ^ 2) - (1 - (ls ^ 2)⁻¹) * ∫ u in (0 : ℝ)..π, q u := by
      have hi1 : IntervalIntegrable (fun u => -c u / ls ^ 2) volume 0 π :=
        ((by fun_prop : Continuous fun u => -c u / ls ^ 2).intervalIntegrable 0 π)
      rw [intervalIntegral.integral_sub hi1
        ((hqc.const_mul _).intervalIntegrable 0 π), intervalIntegral.integral_const_mul]
      congr 1;
      simp_rw [neg_div, intervalIntegral.integral_neg, intervalIntegral.integral_div, hS1_def]
    rw [hlhs, hrhs] at hftc
    have hcoeff : 1 - (ls ^ 2)⁻¹ ≠ 0 := fun he => by
      rcases sq_eq_one_iff.mp (inv_eq_one.mp (show (ls ^ 2)⁻¹ = 1 by linarith)) with h1 | h1
      · exact hls_ne1 h1
      · linarith
    exact (mul_eq_zero.mp
      (by linarith : (1 - (ls ^ 2)⁻¹) * ∫ u in (0 : ℝ)..π, q u = 0)).resolve_left hcoeff
  clear hys_per hys_pos; exact ⟨ls, q, q', hls_pos, hq_per, hqd, by dsimp [q']; fun_prop, hq_int,
    hq_lt_c ls q q' hls_pos hq_per hqd hq_int (fun _ => rfl), fun _ => rfl⟩

/-- For sufficiently large `l_hi > 1`,
the Riccati discriminant `Delta l_hi` is strictly negative. -/
private lemma riccati_delta_neg_hi {c : ℝ → ℝ} {S1 M : ℝ}
    (hM_pos : 0 < M) (hMc : ∀ u ∈ Icc 0 π, |c u| ≤ M)
    (hAcont : ∀ l i j, Continuous fun u => riccatiMat c l u i j)
    (X : ℝ → ℝ → Mat2) (hX0 : ∀ l, X l 0 = 1)
    (hXd : ∀ l u i j, HasDerivAt (fun t => X l t i j) ((riccatiMat c l u * X l u) i j) u)
    (hA_bound : ∀ l : ℝ, 1 ≤ l → ∀ u ∈ Icc 0 π,
      matNorm (riccatiMat c l u) ≤ (M ^ 2 + M + 1) / (1 : ℝ) ^ 2 + 1) :
    ∃ l_hi : ℝ, 1 < l_hi ∧ (X l_hi π).trace - 2 * Real.cosh (S1 / l_hi ^ 2) < 0 := by
  let Binf : Mat2 := !![0, 1; -1, 0]
  let Yinf : ℝ → Mat2 := fun u => !![Real.cos u, Real.sin u; -Real.sin u, Real.cos u]
  have hYinf0 : Yinf 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Yinf]
  have hYinfd : ∀ u i j, HasDerivAt (fun t => Yinf t i j) ((Binf * Yinf u) i j) u := by
    intro u i j; fin_cases i <;> fin_cases j <;>
      (dsimp [Yinf, Binf]; simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp [Yinf, Binf])
    · exact (Real.hasDerivAt_cos u).congr_deriv (by ring)
    · exact (Real.hasDerivAt_sin u).congr_deriv (by ring)
    · exact (Real.hasDerivAt_sin u).neg.congr_deriv (by ring)
    · exact (Real.hasDerivAt_cos u).congr_deriv (by ring)
  let L1 : ℝ := (M ^ 2 + M + 1) / (1 : ℝ) ^ 2 + 1
  let C1 : ℝ := 2 * π * (M ^ 2 + M + 1) * Real.exp (4 * L1 * π)
  let l_hi : ℝ := √(C1 + 2)
  have hC1_nn : 0 ≤ C1 := by positivity
  have hl_hi1 : 1 < l_hi := by
    calc (1 : ℝ) = √1 := by simp
      _ < √(C1 + 2) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hAB : ∀ u ∈ Icc 0 π,
      matNorm (riccatiMat c l_hi u - Binf) ≤ (M ^ 2 + M + 1) / l_hi ^ 2 := by
    intro u hu
    have hcu := hMc u hu
    have hcu2 : c u ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hM_pos])
    refine matNorm_le_iff.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;> dsimp [riccatiMat, Binf]
    · rw [sub_zero, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos (zero_lt_one.trans hl_hi1))]
      exact div_le_div_of_nonneg_right (hcu.trans (by nlinarith)) (sq_nonneg _)
    · rw [show 1 - (l_hi ^ 2)⁻¹ - 1 = -(1 / l_hi ^ 2) by ring, abs_neg,
        abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    · rw [show c u ^ 2 / l_hi ^ 2 - 1 - -1 = c u ^ 2 / l_hi ^ 2 by ring,
        abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (hcu2.trans (by linarith)) (sq_nonneg _)
    · rw [sub_zero, abs_div, abs_of_pos (sq_pos_of_pos (zero_lt_one.trans hl_hi1))]
      exact div_le_div_of_nonneg_right (hcu.trans (by nlinarith)) (sq_nonneg _)
  have hL1_ge1 : 1 ≤ L1 := by
    have : 0 ≤ (M ^ 2 + M + 1) / (1 : ℝ) ^ 2 := by positivity
    dsimp [L1]; linarith
  have hBb : ∀ u ∈ Icc 0 π, matNorm Binf ≤ L1 := fun _ _ =>
    matNorm_le_iff.mpr fun i j => by
      fin_cases i <;> fin_cases j <;> dsimp [Binf] <;> norm_num <;> linarith
  have hε_nn : 0 ≤ (M ^ 2 + M + 1) / l_hi ^ 2 :=
    div_nonneg (by nlinarith [sq_nonneg M]) (sq_nonneg l_hi)
  have hd' := ode2_diff (B := fun _ => Binf) (L := L1) (ε := (M ^ 2 + M + 1) / l_hi ^ 2)
    Real.pi_pos.le (zero_le_one.trans hL1_ge1) hε_nn
    (hAcont l_hi) (fun _ _ => continuous_const) (hX0 l_hi) hYinf0 (hXd l_hi) hYinfd
    (hA_bound l_hi hl_hi1.le) hBb hAB π ⟨Real.pi_pos.le, le_rfl⟩
  have hnorm : matNorm (X l_hi π - Yinf π) ≤ 1 := by
    have hl2 : l_hi ^ 2 = C1 + 2 := Real.sq_sqrt (by linarith)
    have heq : 2 * π * ((M ^ 2 + M + 1) / l_hi ^ 2) * Real.exp (2 * L1 * π) *
        Real.exp (2 * L1 * π) = C1 / (C1 + 2) := by
      dsimp [C1]; rw [hl2, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add,
        show 2 * L1 * π + 2 * L1 * π = 4 * L1 * π by ring]; ring
    rw [heq] at hd'
    exact hd'.trans ((div_le_one (by linarith)).mpr (by linarith))
  have htr_le : (X l_hi π).trace ≤ 0 := by
    have h00 := (abs_le_matNorm _ 0 0).trans hnorm
    have h11 := (abs_le_matNorm _ 1 1).trans hnorm
    simp only [Yinf, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cos_pi] at h00 h11
    rw [Matrix.trace_fin_two]; linarith [(abs_le.mp h00).2, (abs_le.mp h11).2]
  have hch : 1 ≤ Real.cosh (S1 / l_hi ^ 2) := by
    rw [Real.cosh_eq, Real.exp_neg]; have hp := Real.exp_pos (S1 / l_hi ^ 2)
    nlinarith [mul_inv_cancel₀ hp.ne', sq_nonneg (Real.exp (S1 / l_hi ^ 2) - 1)]
  exact ⟨l_hi, hl_hi1, by linarith⟩

/-- For sufficiently small `l_lo ∈ (0, 1)`, the Riccati discriminant `Delta l_lo` is strictly
negative via the lower-triangular gauge transform `Gl u = !![1, 0; c u / l, l⁻¹]`. -/
private lemma riccati_delta_neg_lo {c c' : ℝ → ℝ} {S1 M M' : ℝ}
    (hper : ∀ u, c (u + π) = c u) (hc : Continuous c)
    (hd : ∀ u, HasDerivAt c (c' u) u) (hc' : Continuous c')
    (hS1 : 0 < S1) (hM_pos : 0 < M) (hM'_nn : 0 ≤ M')
    (hMc : ∀ u ∈ Icc 0 π, |c u| ≤ M) (hMc' : ∀ u ∈ Icc 0 π, |c' u| ≤ M')
    (X : ℝ → ℝ → Mat2) (hX0 : ∀ l, X l 0 = 1)
    (hXd : ∀ l u i j, HasDerivAt (fun t => X l t i j) ((riccatiMat c l u * X l u) i j) u) :
    ∃ l_lo : ℝ, 0 < l_lo ∧ l_lo < 1 ∧ (X l_lo π).trace - 2 * Real.cosh (S1 / l_lo ^ 2) < 0 := by
  let CB : ℝ := M + M ^ 2 + M' + 2
  have hCB_pos : 0 < CB := by positivity
  let l_lo : ℝ := min (1 / 2) (S1 / (2 * π * CB + 2))
  have hlo_pos : 0 < l_lo := lt_min (by norm_num) (div_pos hS1 (by positivity))
  have hlo_lt1 : l_lo < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let Gl : ℝ → Mat2 := fun u => !![1, 0; c u / l_lo, l_lo⁻¹]
  let Ginv : ℝ → Mat2 := fun u => !![1, 0; -c u, l_lo]
  let Bl : ℝ → Mat2 := fun u => !![-c u, l_lo - l_lo⁻¹; (c' u - c u ^ 2 - 1) / l_lo, c u]
  let Yl : ℝ → Mat2 := fun u => Gl u * X l_lo u * Ginv 0
  have hlne : l_lo ≠ 0 := hlo_pos.ne'
  have hY0 : Yl 0 = 1 := by
    have hmul : Gl 0 * Ginv 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (dsimp only [Gl, Ginv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          Fin.zero_eta, Fin.mk_one, Fin.isValue]
         rw [Fin.sum_univ_two]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue]; norm_num; try (field_simp [hlne]; try ring))
    simp only [Yl, hX0 l_lo, Matrix.mul_one, hmul]
  have hYd : ∀ u i j, HasDerivAt (fun t => Yl t i j) ((Bl u * Yl u) i j) u := by
    intro u i j
    let Zl : ℝ → Mat2 := fun t => Gl t * X l_lo t
    have hZd : ∀ a b, HasDerivAt (fun t => Zl t a b) ((Bl u * Zl u) a b) u := by
      intro a b
      have h0 := hXd l_lo u 0 b; have h1 := hXd l_lo u 1 b
      simp only [riccatiMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      fin_cases a
      · have heq : (fun t => Zl t 0 b) = fun t => X l_lo t 0 b := by
          ext t; dsimp [Zl, Gl]; simp [Matrix.mul_apply, Fin.sum_univ_two]
        change HasDerivAt (fun t => Zl t 0 b) ((Bl u * Zl u) 0 b) u
        rw [heq]; refine h0.congr_deriv ?_
        simp only [Bl, Zl, Gl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp; ring
      · have heq : (fun t => Zl t 1 b) =
            fun t => c t * l_lo⁻¹ * X l_lo t 0 b + l_lo⁻¹ * X l_lo t 1 b := by
          ext t; dsimp [Zl, Gl]; simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
        change HasDerivAt (fun t => Zl t 1 b) ((Bl u * Zl u) 1 b) u
        rw [heq]
        refine ((((hd u).mul_const l_lo⁻¹).mul h0).add (h1.const_mul l_lo⁻¹)).congr_deriv ?_
        simp only [Bl, Zl, Gl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp; ring
    have heq : (fun t => Yl t i j) =
        fun t => Zl t i 0 * Ginv 0 0 j + Zl t i 1 * Ginv 0 1 j := by
      ext t; simp [Yl, Zl, Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    refine (((hZd i 0).mul_const _).add ((hZd i 1).mul_const _)).congr_deriv ?_
    simp [Yl, Zl, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hBc : ∀ i j, Continuous fun u => Bl u i j := by
    intro i j; fin_cases i <;> fin_cases j <;> dsimp [Bl] <;> fun_prop
  have hBb : ∀ u ∈ Icc 0 π, matNorm (Bl u) ≤ CB / l_lo := by
    intro u hu
    have hcu := hMc u hu; have hcu' := hMc' u hu
    have hcu2 : c u ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hM_pos])
    have h1inv : 1 ≤ l_lo⁻¹ := (one_le_inv₀ hlo_pos).mpr hlo_lt1.le
    refine matNorm_le_iff.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;> dsimp [Bl]
    · have hMCB : M ≤ CB := by dsimp [CB]; nlinarith
      rw [abs_neg, div_eq_mul_inv]
      exact (show |c u| ≤ M * 1 by linarith).trans
        (mul_le_mul hMCB h1inv zero_le_one hCB_pos.le)
    · have h2CB : 2 ≤ CB := by dsimp [CB]; nlinarith
      rw [div_eq_mul_inv, abs_of_nonpos (by linarith)]
      exact (show -(l_lo - l_lo⁻¹) ≤ 2 * l_lo⁻¹ by linarith).trans
        (mul_le_mul_of_nonneg_right h2CB (by positivity))
    · rw [abs_div, abs_of_pos hlo_pos]
      refine div_le_div_of_nonneg_right ?_ hlo_pos.le
      have t1 := abs_sub_le_add (c' u - c u ^ 2) 1
      have t2 := abs_sub_le_add (c' u) (c u ^ 2)
      rw [abs_one] at t1; rw [abs_of_nonneg (sq_nonneg (c u))] at t2
      dsimp [CB]; linarith
    · have hMCB : M ≤ CB := by dsimp [CB]; nlinarith
      rw [div_eq_mul_inv]
      exact (show |c u| ≤ M * 1 by linarith).trans
        (mul_le_mul hMCB h1inv zero_le_one hCB_pos.le)
  have hYb := ode2_bound Real.pi_pos.le (by positivity) hBc hY0 hYd hBb π ⟨Real.pi_pos.le, le_rfl⟩
  have htr_eq : (X l_lo π).trace = (Yl π).trace := by
    have hGp : Gl π = Gl 0 := by have := hper 0; rw [zero_add] at this; simp [Gl, this]
    dsimp [Yl]; rw [hGp, Matrix.trace_mul_comm]
    have hGG : Ginv 0 * Gl 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (dsimp only [Gl, Ginv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          Fin.zero_eta, Fin.mk_one, Fin.isValue]
         rw [Fin.sum_univ_two]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue]; norm_num; try (field_simp [hlne]; try ring))
    rw [← Matrix.mul_assoc, hGG, Matrix.one_mul]
  have htr_le : (X l_lo π).trace ≤ 2 * Real.exp (2 * π * CB / l_lo) := by
    rw [htr_eq, Matrix.trace_fin_two]
    have h0 := (abs_le_matNorm _ 0 0).trans hYb
    have h1 := (abs_le_matNorm _ 1 1).trans hYb
    rw [show 2 * (CB / l_lo) * π = 2 * π * CB / l_lo by ring] at h0 h1
    linarith [le_abs_self (Yl π 0 0), le_abs_self (Yl π 1 1)]
  have hcosh_gt : 2 * Real.exp (2 * π * CB / l_lo) < 2 * Real.cosh (S1 / l_lo ^ 2) := by
    have h1 : Real.exp (S1 / l_lo ^ 2) < 2 * Real.cosh (S1 / l_lo ^ 2) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(S1 / l_lo ^ 2))]
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : 2 * Real.exp (2 * π * CB / l_lo) ≤ Real.exp (2 * π * CB / l_lo + 1) := by
      rw [Real.exp_add, mul_comm (Real.exp _) (Real.exp 1)]
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    have h4 : 2 * π * CB / l_lo + 1 < S1 / l_lo ^ 2 := by
      have hdiv : 2 * π * CB + 2 ≤ S1 / l_lo := by
        rw [le_div_iff₀ hlo_pos]
        calc (2 * π * CB + 2) * l_lo
            ≤ (2 * π * CB + 2) * (S1 / (2 * π * CB + 2)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = S1 := mul_div_cancel₀ S1 (by positivity)
      have hlt : (2 * π * CB + l_lo) / l_lo < S1 / l_lo / l_lo :=
        div_lt_div_of_pos_right (by linarith) hlo_pos
      rwa [div_div, ← sq, add_div, div_self hlne] at hlt
    exact lt_of_le_of_lt h3 ((Real.exp_lt_exp.mpr h4).trans h1)
  exact ⟨l_lo, hlo_pos, hlo_lt1, by linarith⟩

private lemma periodic_riccati_exists {c c' : ℝ → ℝ} (hper : ∀ u, c (u + π) = c u)
    (hd : ∀ u, HasDerivAt c (c' u) u) (hc' : Continuous c')
    (hstrict : ∀ u, c' u < 1 + c u ^ 2) (hS1 : 0 < ∫ u in (0 : ℝ)..π, c u) :
    ∃ (ls : ℝ) (q q' : ℝ → ℝ), 0 < ls ∧ (∀ u, q (u + π) = q u) ∧
      (∀ u, HasDerivAt q (q' u) u) ∧ Continuous q' ∧
      (∫ u in (0 : ℝ)..π, q u = 0) ∧ (∀ u, q u < c u) ∧
      (∀ u, q' u = 1 + q u ^ 2 - (c u - q u) ^ 2 / ls ^ 2) := by
  have hc : Continuous c := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  let S1 : ℝ := ∫ u in (0 : ℝ)..π, c u
  have hper_fn : Function.Periodic c π := hper
  obtain ⟨um, -, hum⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr Real.pi_pos.le)
    hc.abs.continuousOn
  obtain ⟨um', -, hum'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr Real.pi_pos.le)
    hc'.abs.continuousOn
  let M : ℝ := |c um| + 1
  let M' : ℝ := |c' um'| + 1
  have hM_pos : 0 < M := by positivity
  have hMc : ∀ u ∈ Icc 0 π, |c u| ≤ M := fun u hu => (hum hu).trans (by dsimp [M]; linarith)
  have hMc' : ∀ u ∈ Icc 0 π, |c' u| ≤ M' := fun u hu => (hum' hu).trans (by dsimp [M']; linarith)
  have hq_lt_c : ∀ (ls : ℝ) (q q' : ℝ → ℝ), 0 < ls → (∀ u, q (u + π) = q u) →
      (∀ u, HasDerivAt q (q' u) u) → (∫ u in (0 : ℝ)..π, q u = 0) →
      (∀ u, q' u = 1 + q u ^ 2 - (c u - q u) ^ 2 / ls ^ 2) → ∀ u, q u < c u := by
    intro ls q q' _ hqp hqd hq0 hqode
    let g : ℝ → ℝ := fun u => c u - q u
    have hgc : Continuous g :=
      hc.sub (continuous_iff_continuousAt.mpr fun u => (hqd u).continuousAt)
    have hgd : ∀ u, HasDerivAt g (c' u - q' u) u := fun u => (hd u).sub (hqd u)
    have hgp : ∀ u, g (u + π) = g u := fun u => by simp [g, hper u, hqp u]
    have hg_root_neg : ∀ u, g u = 0 → c' u - q' u < 0 := by
      intro u hu
      have hcu : q u = c u := by dsimp [g] at hu; linarith
      rw [hqode u, hcu, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]
      linarith [hstrict u]
    have hpos_ex : ∃ u1 ∈ Icc 0 π, 0 < g u1 := by
      by_contra h; have hle : ∀ u ∈ Icc 0 π, g u ≤ 0 := fun u hu => not_lt.mp (h ⟨u, hu, ·⟩)
      have hint : ∫ u in (0 : ℝ)..π, g u ≤ 0 := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le]
        exact setIntegral_nonpos measurableSet_Ioc fun u hu => hle u ⟨hu.1.le, hu.2⟩
      have heq : ∫ u in (0 : ℝ)..π, g u = S1 := by
        dsimp [g]; rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 π)
          ((continuous_iff_continuousAt.mpr fun u => (hqd u).continuousAt).intervalIntegrable 0 π),
          hq0, sub_zero]
      linarith
    obtain ⟨u1, hu1, hgu1⟩ := hpos_ex
    by_contra h; obtain ⟨u0, hu0'⟩ := not_forall.mp h
    have hu0 : g u0 ≤ 0 := sub_nonpos.mpr (not_lt.mp hu0')
    have hgp_z : ∀ (k : ℤ) u, g (u + k * π) = g u := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        intro u
        rw [show u + ((k : ℤ) + 1 : ℤ) * π = u + (k : ℤ) * π + π by push_cast; ring, hgp, ih]
      | pred k ih =>
        intro u
        have h1 := hgp (u + (-(k : ℤ) - 1 : ℤ) * π)
        rw [show u + (-(k : ℤ) - 1 : ℤ) * π + π = u + (-(k : ℤ) : ℤ) * π by push_cast; ring] at h1
        rw [← h1, ih]
    let k0 : ℤ := -⌊u0 / π⌋
    let v0 : ℝ := u0 + k0 * π
    have hv0_hi : v0 ≤ π := by
      have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (u0 / π))
      dsimp [v0, k0]; push_cast; linarith
    have hgv0 : g v0 ≤ 0 := by dsimp [v0]; rw [hgp_z]; dsimp [g]; linarith
    let v1 : ℝ := if v0 ≤ u1 then u1 else u1 + π
    have hv01 : v0 ≤ v1 := by
      dsimp [v1]; split_ifs with h
      · exact h
      · linarith [hu1.1]
    have hgv1 : 0 < g v1 := by
      dsimp [v1]; split_ifs
      · exact hgu1
      · rwa [hgp]
    let S : Set ℝ := {s ∈ Icc v0 v1 | g s ≤ 0}
    have hSne : S.Nonempty := ⟨v0, ⟨le_rfl, hv01⟩, hgv0⟩
    have hSbdd : BddAbove S := ⟨v1, fun s hs => hs.1.2⟩
    let r : ℝ := sSup S
    have hrS : r ∈ S := (isClosed_Icc.inter (isClosed_le hgc continuous_const)).csSup_mem hSne hSbdd
    have hrv1 : r < v1 := lt_of_le_of_ne hrS.1.2 fun he => by rw [he] at hrS; linarith [hrS.2]
    have hgr0 : g r = 0 := by
      refine le_antisymm hrS.2 ?_
      by_contra h; have hneg := not_le.mp h
      obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.mp
        (hgc.continuousAt.eventually (gt_mem_nhds hneg))
      let s' : ℝ := min v1 (r + δ / 2)
      have hs'S : s' ∈ S := ⟨⟨hrS.1.1.trans (le_min hrv1.le (by linarith)), min_le_left _ _⟩,
        (hδs (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_min hrv1.le (by linarith)))]
          linarith [min_le_right v1 (r + δ / 2)])).le⟩
      linarith [le_csSup hSbdd hs'S, lt_min hrv1 (show r < r + δ / 2 by linarith)]
    have hpos_right : ∀ s ∈ Ioc r v1, 0 < g s := fun s hs => by
      by_contra h; exact hs.1.not_ge (le_csSup hSbdd ⟨⟨hrS.1.1.trans hs.1.le, hs.2⟩, not_lt.mp h⟩)
    have hderiv_nn : 0 ≤ c' r - q' r := by
      let sn : ℕ → ℝ := fun n => r + (v1 - r) / ((n : ℝ) + 2)
      have hsn_gt : ∀ n, r < sn n := fun n =>
        lt_add_of_pos_right r (div_pos (sub_pos.mpr hrv1) (by positivity))
      have hsn_le : ∀ n, sn n ≤ v1 := fun n => by
        dsimp [sn]
        linarith [div_le_self (sub_pos.mpr hrv1).le
          (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) n])]
      have hsn_t : Tendsto sn atTop (𝓝[{r}ᶜ] r) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => (hsn_gt n).ne')
        have h0 : Tendsto (fun n : ℕ => (v1 - r) * ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (v1 - r)
        simpa [sn, div_eq_mul_inv] using h0.const_add r
      refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp (hgd r)).comp hsn_t)
        (Eventually.of_forall fun n => ?_)
      change 0 ≤ slope g r (sn n)
      rw [slope_def_field, hgr0, sub_zero]
      exact div_nonneg (hpos_right (sn n) ⟨hsn_gt n, hsn_le n⟩).le (sub_pos.mpr (hsn_gt n)).le
    linarith [hg_root_neg r hgr0]
  have hAcont : ∀ l : ℝ, ∀ i j, Continuous fun u => riccatiMat c l u i j := by
    intro l i j; fin_cases i <;> fin_cases j <;> dsimp [riccatiMat] <;> fun_prop
  have hAtr : ∀ l u, (riccatiMat c l u).trace = 0 := fun l u => by
    simp [riccatiMat, Matrix.trace_fin_two]; ring
  have hex : ∀ l : ℝ, ∃ X : ℝ → Mat2, X 0 = 1 ∧
      (∀ u i j, HasDerivAt (fun t => X t i j) ((riccatiMat c l u * X u) i j) u) ∧
      ∀ u, (X u).det = 1 := fun l => linear_ode_2x2 _ (hAcont l) (hAtr l)
  choose X hX0 hXd hXdet using hex
  have hXfloq : ∀ l u, X l (u + π) = X l u * X l π := fun l u =>
    ode2_floquet (hAcont l) (fun t => by simp [riccatiMat, hper t]) (hX0 l) (hXd l) (hXdet l π) u
  have hA_bound : ∀ {a : ℝ}, 0 < a → ∀ l : ℝ, a ≤ l → ∀ u ∈ Icc 0 π,
      matNorm (riccatiMat c l u) ≤ (M ^ 2 + M + 1) / a ^ 2 + 1 := by
    intro a ha l hl u hu
    have hinv : (l ^ 2)⁻¹ ≤ (a ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos ha) (sq_le_sq' (by linarith) hl)
    have hcu : |c u| ≤ M := hMc u hu
    have hcu2 : c u ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hM_pos])
    refine matNorm_le_iff.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;> dsimp [riccatiMat]
    · rw [div_eq_mul_inv, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg l))]
      refine (mul_le_mul hcu hinv (inv_nonneg.mpr (sq_nonneg l)) hM_pos.le).trans ?_
      rw [← div_eq_mul_inv]
      linarith [div_le_div_of_nonneg_right (show M ≤ M ^ 2 + M + 1 by nlinarith)
        (sq_pos_of_pos ha).le]
    · have h0 : |1 - (l ^ 2)⁻¹| ≤ 1 + (a ^ 2)⁻¹ := by
        refine (abs_sub_le_add 1 ((l ^ 2)⁻¹)).trans ?_
        rw [abs_one, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg l))]
        exact add_le_add_right hinv 1
      refine h0.trans ?_
      have : (a ^ 2)⁻¹ ≤ (M ^ 2 + M + 1) / a ^ 2 := by
        rw [show (a ^ 2)⁻¹ = 1 / a ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by nlinarith) (sq_pos_of_pos ha).le
      linarith
    · have h0 : |c u ^ 2 / l ^ 2 - 1| ≤ c u ^ 2 * (l ^ 2)⁻¹ + 1 :=
        (abs_sub_le_add _ _).trans (by
          rw [abs_one, div_eq_mul_inv,
            abs_of_nonneg (mul_nonneg (sq_nonneg (c u)) (inv_nonneg.mpr (sq_nonneg l)))])
      have h1 : c u ^ 2 * (l ^ 2)⁻¹ ≤ M ^ 2 * (a ^ 2)⁻¹ :=
        mul_le_mul hcu2 hinv (by positivity) (sq_nonneg M)
      have h2 : M ^ 2 * (a ^ 2)⁻¹ ≤ (M ^ 2 + M + 1) / a ^ 2 := by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (by linarith) (sq_pos_of_pos ha).le
      linarith
    · rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg l))]
      refine (mul_le_mul hcu hinv (inv_nonneg.mpr (sq_nonneg l)) hM_pos.le).trans ?_
      rw [← div_eq_mul_inv]
      linarith [div_le_div_of_nonneg_right (show M ≤ M ^ 2 + M + 1 by nlinarith)
        (sq_pos_of_pos ha).le]
  have hX_lip : ∀ {a : ℝ}, 0 < a → ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ l1 l2 : ℝ, a ≤ l1 → a ≤ l2 → ∀ u ∈ Icc 0 π,
        matNorm (X l1 u - X l2 u) ≤ C0 * |(l1 ^ 2)⁻¹ - (l2 ^ 2)⁻¹| := by
    intro a ha
    let L : ℝ := (M ^ 2 + M + 1) / a ^ 2 + 1
    let Km : ℝ := M ^ 2 + M + 1
    refine ⟨2 * π * Km * Real.exp (4 * L * π), by positivity, fun l1 l2 hl1 hl2 u hu => ?_⟩
    have hdiff_A : ∀ t ∈ Icc 0 π,
        matNorm (riccatiMat c l1 t - riccatiMat c l2 t) ≤ Km * |(l1 ^ 2)⁻¹ - (l2 ^ 2)⁻¹| := by
      intro t ht
      have hct := hMc t ht
      have hct2 : c t ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hM_pos])
      refine matNorm_le_iff.mpr fun i j => ?_
      fin_cases i <;> fin_cases j <;> dsimp [riccatiMat]
      · rw [show -c t / l1 ^ 2 - -c t / l2 ^ 2 = -c t * ((l1 ^ 2)⁻¹ - (l2 ^ 2)⁻¹) by ring,
          abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_right (hct.trans (by dsimp [Km]; nlinarith)) (abs_nonneg _)
      · rw [show 1 - (l1 ^ 2)⁻¹ - (1 - (l2 ^ 2)⁻¹) = -((l1 ^ 2)⁻¹ - (l2 ^ 2)⁻¹) by ring, abs_neg]
        exact le_mul_of_one_le_left (abs_nonneg _) (by dsimp [Km]; nlinarith)
      · rw [show c t ^ 2 / l1 ^ 2 - 1 - (c t ^ 2 / l2 ^ 2 - 1) =
            c t ^ 2 * ((l1 ^ 2)⁻¹ - (l2 ^ 2)⁻¹) by ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hct2.trans (by dsimp [Km]; linarith)) (abs_nonneg _)
      · rw [show c t / l1 ^ 2 - c t / l2 ^ 2 = c t * ((l1 ^ 2)⁻¹ - (l2 ^ 2)⁻¹) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right (hct.trans (by dsimp [Km]; nlinarith)) (abs_nonneg _)
    have hd' := ode2_diff Real.pi_pos.le (by positivity) (by positivity) (hAcont l1) (hAcont l2)
      (hX0 l1) (hX0 l2) (hXd l1) (hXd l2) (hA_bound ha l1 hl1) (hA_bound ha l2 hl2) hdiff_A u hu
    refine hd'.trans ?_
    have hexp : Real.exp (2 * L * π) * Real.exp (2 * L * u) ≤ Real.exp (4 * L * π) := by
      rw [← Real.exp_add]
      have hL0 : 0 ≤ L := by dsimp [L]; positivity
      exact Real.exp_le_exp.mpr (by nlinarith [hu.2])
    have hnn : 0 ≤ 2 * π * Km * |(l1 ^ 2)⁻¹ - (l2 ^ 2)⁻¹| := by positivity
    calc 2 * π * (Km * |(l1 ^ 2)⁻¹ - (l2 ^ 2)⁻¹|) * Real.exp (2 * L * π) * Real.exp (2 * L * u)
        = 2 * π * Km * |(l1 ^ 2)⁻¹ - (l2 ^ 2)⁻¹| *
            (Real.exp (2 * L * π) * Real.exp (2 * L * u)) := by ring
      _ ≤ 2 * π * Km * |(l1 ^ 2)⁻¹ - (l2 ^ 2)⁻¹| * Real.exp (4 * L * π) :=
          mul_le_mul_of_nonneg_left hexp hnn
      _ = 2 * π * Km * Real.exp (4 * L * π) * |(l1 ^ 2)⁻¹ - (l2 ^ 2)⁻¹| := by ring
  have hX_joint : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => X p.1 p.2 i j) (Ioi 0 ×ˢ Icc 0 π) := by
    intro i j ⟨l0, u0⟩ ⟨hl0, _⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hl0' : 0 < l0 := hl0
    obtain ⟨C0, hC0, hlip⟩ := hX_lip (half_pos hl0')
    have hinv_c : ContinuousAt (fun l : ℝ => (l ^ 2)⁻¹) l0 :=
      ContinuousAt.inv₀ (continuous_pow 2).continuousAt (pow_ne_zero 2 hl0'.ne')
    obtain ⟨δ1, hδ1, hδ1s⟩ := Metric.continuousAt_iff.mp hinv_c (ε / (2 * (C0 + 1)))
      (div_pos hε (by positivity))
    obtain ⟨δ2, hδ2, hδ2s⟩ := Metric.continuousAt_iff.mp (hXd l0 u0 i j).continuousAt
      (ε / 2) (half_pos hε)
    refine ⟨min (l0 / 2) (min δ1 δ2), lt_min (half_pos hl0') (lt_min hδ1 hδ2), ?_⟩
    rintro ⟨l, u⟩ ⟨_, hu⟩ hdist
    rw [Prod.dist_eq] at hdist
    have hdl : |l - l0| < min (l0 / 2) (min δ1 δ2) := (le_max_left _ _).trans_lt hdist
    have hdu : |u - u0| < min (l0 / 2) (min δ1 δ2) := (le_max_right _ _).trans_lt hdist
    have hla : l0 / 2 ≤ l := by
      have := (abs_lt.mp (hdl.trans_le (min_le_left _ _))).1; linarith
    have h1 : |X l u i j - X l0 u i j| < ε / 2 := by
      have hb := (abs_le_matNorm _ i j).trans (hlip l l0 hla (by linarith) u hu)
      have hi : |(l ^ 2)⁻¹ - (l0 ^ 2)⁻¹| < ε / (2 * (C0 + 1)) :=
        hδ1s (hdl.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      calc |X l u i j - X l0 u i j| ≤ C0 * |(l ^ 2)⁻¹ - (l0 ^ 2)⁻¹| := hb
        _ ≤ C0 * (ε / (2 * (C0 + 1))) := mul_le_mul_of_nonneg_left hi.le hC0
        _ < (C0 + 1) * (ε / (2 * (C0 + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
        _ = ε / 2 := by field_simp
    have h2 : |X l0 u i j - X l0 u0 i j| < ε / 2 :=
      hδ2s (hdu.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq]
    linarith [abs_sub_le (X l u i j) (X l0 u i j) (X l0 u0 i j)]
  let Delta : ℝ → ℝ := fun l => (X l π).trace - 2 * Real.cosh (S1 / l ^ 2)
  have hDelta_cont : ContinuousOn Delta (Ioi 0) := by
    have htr_c : ContinuousOn (fun l : ℝ => (X l π).trace) (Ioi 0) := by
      simp only [Matrix.trace_fin_two]
      have hsub : ∀ l ∈ Ioi (0 : ℝ), (l, π) ∈ Ioi (0 : ℝ) ×ˢ Icc 0 π :=
        fun _ hl => ⟨hl, ⟨Real.pi_pos.le, le_rfl⟩⟩
      exact ((hX_joint 0 0).comp (continuousOn_id.prodMk continuousOn_const) hsub).add
        ((hX_joint 1 1).comp (continuousOn_id.prodMk continuousOn_const) hsub)
    refine htr_c.sub (continuousOn_const.mul (Real.continuous_cosh.comp_continuousOn ?_))
    exact continuousOn_const.div (continuous_pow 2).continuousOn
      fun l (hl : 0 < l) => pow_ne_zero 2 hl.ne'
  -- Explicit monodromy at `l = 1` and periodic Riccati solution `q1`.
  let Cu : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, c t
  let Eu : ℝ → ℝ := fun u => Real.exp (Cu u)
  let Ju : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, Real.exp (-2 * Cu t) * (c t ^ 2 - 1)
  have hCud : ∀ u, HasDerivAt Cu (c u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
      (hc.stronglyMeasurableAtFilter volume (𝓝 u)) hc.continuousAt
  have hCuc : Continuous Cu := continuous_iff_continuousAt.mpr fun u => (hCud u).continuousAt
  have hJud : ∀ u, HasDerivAt Ju (Real.exp (-2 * Cu u) * (c u ^ 2 - 1)) u := fun u => by
    have hg : Continuous fun t => Real.exp (-2 * Cu t) * (c t ^ 2 - 1) := by fun_prop
    exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 u)
      (hg.stronglyMeasurableAtFilter volume (𝓝 u)) hg.continuousAt
  have hX1 : ∀ u, X 1 u = !![(Eu u)⁻¹, 0; Eu u * Ju u, Eu u] := by
    let Y1 : ℝ → Mat2 := fun u => !![(Eu u)⁻¹, 0; Eu u * Ju u, Eu u]
    have hY10 : Y1 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y1, Eu, Cu, Ju]
    have hY1d : ∀ u i j, HasDerivAt (fun t => Y1 t i j) ((riccatiMat c 1 u * Y1 u) i j) u := by
      intro u i j
      have hEd : HasDerivAt Eu (Eu u * c u) u := (hCud u).exp
      fin_cases i <;> fin_cases j <;>
        (dsimp [Y1, riccatiMat]; simp only [Matrix.mul_apply, Fin.sum_univ_two];
         dsimp [Y1, riccatiMat])
      · exact (hEd.inv (Real.exp_ne_zero _)).congr_deriv (by field_simp; ring)
      · simpa using hasDerivAt_const u (0 : ℝ)
      · refine (hEd.mul (hJud u)).congr_deriv ?_
        have he2 : Eu u * Real.exp (-2 * Cu u) = (Eu u)⁻¹ := by
          dsimp [Eu]; rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
        calc Eu u * c u * Ju u + Eu u * (Real.exp (-2 * Cu u) * (c u ^ 2 - 1))
            = c u * (Eu u * Ju u) + (c u ^ 2 - 1) * (Eu u * Real.exp (-2 * Cu u)) := by ring
          _ = (c u ^ 2 / 1 ^ 2 - 1) * (Eu u)⁻¹ + c u / 1 ^ 2 * (Eu u * Ju u) := by rw [he2]; ring
      · exact hEd.congr_deriv (by ring)
    exact ode2_unique (hAcont 1) (hX0 1) hY10 (hXd 1) hY1d
  have hden_pos : 0 < 1 - Real.exp (-2 * S1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let q1 : ℝ → ℝ := fun u => Eu u ^ 2 * (Ju π / (1 - Real.exp (-2 * S1)) - Ju u)
  let q1' : ℝ → ℝ := fun u => 2 * c u * q1 u + (1 - c u ^ 2)
  have hq1d : ∀ u, HasDerivAt q1 (q1' u) u := fun u => by
    have hE2 : HasDerivAt (fun t => Eu t ^ 2) (2 * c u * Eu u ^ 2) u :=
      ((hCud u).exp.pow 2).congr_deriv (by ring)
    have hsub : HasDerivAt (fun t => Ju π / (1 - Real.exp (-2 * S1)) - Ju t)
        (-(Real.exp (-2 * Cu u) * (c u ^ 2 - 1))) u := by
      simpa using (hJud u).const_sub (Ju π / (1 - Real.exp (-2 * S1)))
    refine (hE2.mul hsub).congr_deriv ?_
    have he : Eu u ^ 2 * Real.exp (-2 * Cu u) = 1 := by
      dsimp [Eu]; rw [← Real.exp_nat_mul, ← Real.exp_add]
      convert Real.exp_zero using 2; push_cast; ring
    dsimp [q1', q1]; linear_combination -(c u ^ 2 - 1) * he
  have hq1_per : ∀ u, q1 (u + π) = q1 u := by
    clear hper_fn hCud hCuc hJud; intro u
    have hCu_p : ∀ t, Cu (t + π) = Cu t + S1 := fun t => by
      dsimp [Cu, S1]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
        (hc.intervalIntegrable t (t + π))]
      congr 1; exact periodic_pi_integral hper (fun a b => hc.intervalIntegrable a b) t
    have hJu_p : Ju (u + π) = Ju π + Real.exp (-2 * S1) * Ju u := by
      have hg : Continuous fun t => Real.exp (-2 * Cu t) * (c t ^ 2 - 1) := by fun_prop
      dsimp [Ju]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 π)
        (hg.intervalIntegrable π (u + π))]
      have hshift : ∫ t in π..(u + π), Real.exp (-2 * Cu t) * (c t ^ 2 - 1) =
          Real.exp (-2 * S1) * ∫ t in (0 : ℝ)..u, Real.exp (-2 * Cu t) * (c t ^ 2 - 1) := by
        have h1 := intervalIntegral.integral_comp_add_right
          (fun t => Real.exp (-2 * Cu t) * (c t ^ 2 - 1)) π (a := 0) (b := u)
        rw [zero_add] at h1; rw [← h1, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hCu_p t, hper t, show -2 * (Cu t + S1) = -2 * S1 + -2 * Cu t by ring, Real.exp_add]
        ring
      rw [hshift]
    have hEu_p : Eu (u + π) ^ 2 = Eu u ^ 2 * Real.exp (2 * S1) := by
      dsimp [Eu]; rw [hCu_p u, Real.exp_add, mul_pow, sq (Real.exp S1), ← Real.exp_add, two_mul]
    have hd0 : 1 - Real.exp (-2 * S1) ≠ 0 := hden_pos.ne'
    have hexp1 : Real.exp (2 * S1) * Real.exp (-2 * S1) = 1 := by rw [← Real.exp_add]; simp
    dsimp [q1]; rw [hEu_p, hJu_p]
    have hsub_eq : Ju π / (1 - Real.exp (-2 * S1)) - (Ju π + Real.exp (-2 * S1) * Ju u) =
        Real.exp (-2 * S1) * (Ju π / (1 - Real.exp (-2 * S1)) - Ju u) := by
      generalize he : Real.exp (-2 * S1) = e
      have hd0' : 1 - e ≠ 0 := he ▸ hd0
      field_simp [hd0']; ring
    rw [hsub_eq]
    linear_combination (Eu u ^ 2 * (Ju π / (1 - Real.exp (-2 * S1)) - Ju u)) * hexp1
  have hq1_ode : ∀ u, q1' u = 1 + q1 u ^ 2 - (c u - q1 u) ^ 2 / 1 ^ 2 := fun u => by
    dsimp [q1']; ring
  have hq1c : Continuous q1 := continuous_iff_continuousAt.mpr fun u => (hq1d u).continuousAt
  by_cases hq1_int : ∫ u in (0 : ℝ)..π, q1 u = 0
  · exact ⟨1, q1, q1', zero_lt_one, hq1_per, hq1d, by dsimp [q1']; fun_prop,
      hq1_int, hq_lt_c 1 q1 q1' zero_lt_one hq1_per hq1d hq1_int hq1_ode, hq1_ode⟩
  clear hq1d hq1_per hq1_ode; have hDelta1 : Delta 1 = 0 := by
    dsimp [Delta]; rw [hX1 π]
    simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one,
      div_one, one_pow, Eu, Cu, Real.cosh_eq]
    change (Real.exp S1)⁻¹ + Real.exp S1 - _ = 0
    rw [Real.exp_neg]; ring
  have hDelta_deriv : HasDerivAt Delta (4 * Real.sinh S1 * ∫ u in (0 : ℝ)..π, q1 u) 1 := by
    let Km : ℝ → Mat2 := fun u => !![-c u, -1; c u ^ 2, c u]
    let φ : ℝ → ℝ := fun l =>
      ∫ u in (0 : ℝ)..π, (X 1 π * (adj2 (X 1 u) * Km u * X l u)).trace
    have htr_diff : ∀ l : ℝ, 0 < l → (X l π).trace - (X 1 π).trace = ((l ^ 2)⁻¹ - 1) * φ l := by
      intro l _
      have hduh : adj2 (X 1 π) * X l π - 1 = Matrix.of fun i j =>
          ∫ u in (0 : ℝ)..π,
            (adj2 (X 1 u) * (riccatiMat c l u - riccatiMat c 1 u) * X l u) i j := by
        ext i j; exact ode2_duhamel (hAcont l) (hAcont 1) (hAtr 1) (hX0 l) (hX0 1)
          (hXd l) (hXd 1) (hXdet 1) i j
      have hA_eq : ∀ u, riccatiMat c l u - riccatiMat c 1 u = ((l ^ 2)⁻¹ - 1) • Km u := fun u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [riccatiMat, Km] <;> ring
      have hXl : X l π - X 1 π = X 1 π * (adj2 (X 1 π) * X l π - 1) := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
          mul_adj2_eq_one (hXdet 1 π), Matrix.one_mul]
      have hXc1 : ∀ a b, Continuous fun u => X 1 u a b := fun a b =>
        continuous_iff_continuousAt.mpr fun u => (hXd 1 u a b).continuousAt
      have hXcl : ∀ a b, Continuous fun u => X l u a b := fun a b =>
        continuous_iff_continuousAt.mpr fun u => (hXd l u a b).continuousAt
      have hg_int : ∀ a b, IntervalIntegrable
          (fun u => (adj2 (X 1 u) * Km u * X l u) a b) volume 0 π := fun a b =>
        (by
          simp only [adj2, Km, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop :
          Continuous fun u => (adj2 (X 1 u) * Km u * X l u) a b).intervalIntegrable 0 π
      have hentry : ∀ i j, (adj2 (X 1 π) * X l π - 1) i j =
          ((l ^ 2)⁻¹ - 1) * ∫ u in (0 : ℝ)..π, (adj2 (X 1 u) * Km u * X l u) i j := by
        intro i j
        have := congr_arg (fun M : Mat2 => M i j) hduh
        simp only [Matrix.of_apply, hA_eq] at this
        rw [this, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ => by
          simp
      rw [show (X l π).trace - (X 1 π).trace = (X l π - X 1 π).trace by
        simp [Matrix.trace_fin_two], hXl, Matrix.trace_fin_two,
        Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
        hentry 0 0, hentry 1 0, hentry 0 1, hentry 1 1]
      dsimp [φ]
      have h1 := ((hg_int 0 0).const_mul (X 1 π 0 0)).add ((hg_int 1 0).const_mul (X 1 π 0 1))
      have h2 := ((hg_int 0 1).const_mul (X 1 π 1 0)).add ((hg_int 1 1).const_mul (X 1 π 1 1))
      have hsum := intervalIntegral.integral_add h1 h2
      rw [intervalIntegral.integral_add ((hg_int 0 0).const_mul _) ((hg_int 1 0).const_mul _),
        intervalIntegral.integral_add ((hg_int 0 1).const_mul _) ((hg_int 1 1).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hsum
      have hφeq : (∫ u in (0 : ℝ)..π,
          (X 1 π 0 0 * (adj2 (X 1 u) * Km u * X l u) 0 0 +
           X 1 π 0 1 * (adj2 (X 1 u) * Km u * X l u) 1 0 +
           (X 1 π 1 0 * (adj2 (X 1 u) * Km u * X l u) 0 1 +
            X 1 π 1 1 * (adj2 (X 1 u) * Km u * X l u) 1 1))) =
          ∫ u in (0 : ℝ)..π, (X 1 π * (adj2 (X 1 u) * Km u * X l u)).trace :=
        intervalIntegral.integral_congr fun u _ => by
          simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← hφeq, hsum]; ring
    have hφ_cont : ContinuousAt φ 1 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      let W : ℝ → Mat2 := fun u => X 1 π * (adj2 (X 1 u) * Km u)
      have hXc1 : ∀ a b, Continuous fun u => X 1 u a b := fun a b =>
        continuous_iff_continuousAt.mpr fun u => (hXd 1 u a b).continuousAt
      have hWc : Continuous fun u => matNorm (W u) := by
        have he : ∀ a b, Continuous fun u => W u a b := fun a b => by
          simp only [W, adj2, Km, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop
        exact ((he 0 0).abs.max (he 0 1).abs).max ((he 1 0).abs.max (he 1 1).abs)
      obtain ⟨uw, -, huw⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr Real.pi_pos.le)
        hWc.continuousOn
      let Bw : ℝ := matNorm (W uw) + 1
      have hBw : 0 < Bw := by have := matNorm_nonneg (W uw); positivity
      obtain ⟨C0, hC0, hlip⟩ := hX_lip one_half_pos
      have hinv_c : ContinuousAt (fun l : ℝ => (l ^ 2)⁻¹) 1 :=
        ContinuousAt.inv₀ (continuous_pow 2).continuousAt (by norm_num)
      obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.mp hinv_c
        (ε / (4 * π * Bw * (C0 + 1))) (div_pos hε (by positivity))
      refine ⟨min (1 / 2) δ, lt_min (by norm_num) hδ, fun l hl => ?_⟩
      have hl2 : (1 : ℝ) / 2 ≤ l := by
        have := (abs_lt.mp ((show |l - 1| < _ from hl).trans_le (min_le_left _ _))).1; linarith
      have hi : |(l ^ 2)⁻¹ - 1| < ε / (4 * π * Bw * (C0 + 1)) := by
        simpa [Real.dist_eq] using hδs (lt_of_lt_of_le hl (min_le_right _ _))
      have hint_l : ∀ r : ℝ, IntervalIntegrable (fun u => (W u * X r u).trace) volume 0 π := by
        intro r
        have hXcr : ∀ a b, Continuous fun u => X r u a b := fun a b =>
          continuous_iff_continuousAt.mpr fun u => (hXd r u a b).continuousAt
        exact (by
          simp only [W, adj2, Km, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one];
              fun_prop :
          Continuous fun u => (W u * X r u).trace).intervalIntegrable 0 π
      have hφsub : φ l - φ 1 = ∫ u in (0 : ℝ)..π, (W u * (X l u - X 1 u)).trace := by
        have h1 : φ l = ∫ u in (0 : ℝ)..π, (W u * X l u).trace :=
          intervalIntegral.integral_congr fun u _ => by simp [W, Matrix.mul_assoc]
        have h2 : φ 1 = ∫ u in (0 : ℝ)..π, (W u * X 1 u).trace :=
          intervalIntegral.integral_congr fun u _ => by simp [W, Matrix.mul_assoc]
        rw [h1, h2, ← intervalIntegral.integral_sub (hint_l l) (hint_l 1)]
        exact intervalIntegral.integral_congr fun u _ => by
          simp [Matrix.mul_sub, Matrix.trace_fin_two]
      rw [Real.dist_eq, hφsub]
      have hle : |∫ u in (0 : ℝ)..π, (W u * (X l u - X 1 u)).trace| ≤
          (4 * Bw * (C0 * |(l ^ 2)⁻¹ - 1|)) * |π - 0| := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
        rw [Real.norm_eq_abs]
        rw [uIoc_of_le Real.pi_pos.le] at hu
        have hu' : u ∈ Icc 0 π := ⟨hu.1.le, hu.2⟩
        have hWu : matNorm (W u) ≤ Bw := (huw hu').trans (by dsimp [Bw]; linarith)
        have hXu : matNorm (X l u - X 1 u) ≤ C0 * |(l ^ 2)⁻¹ - 1| := by
          simpa using hlip l 1 hl2 (by norm_num) u hu'
        have h00 := abs_mul_entry_le (W u) (X l u - X 1 u) 0 0
        have h11 := abs_mul_entry_le (W u) (X l u - X 1 u) 1 1
        have hmn := matNorm_nonneg (X l u - X 1 u)
        have htr_le : |(W u * (X l u - X 1 u)).trace| ≤
            |(W u * (X l u - X 1 u)) 0 0| + |(W u * (X l u - X 1 u)) 1 1| := by
          rw [Matrix.trace_fin_two]; exact abs_add_le _ _
        nlinarith
      rw [sub_zero, abs_of_pos Real.pi_pos] at hle
      refine lt_of_le_of_lt hle ?_
      calc 4 * Bw * (C0 * |(l ^ 2)⁻¹ - 1|) * π
          ≤ 4 * π * Bw * (C0 + 1) * |(l ^ 2)⁻¹ - 1| := by
            have : 0 ≤ 4 * π * Bw * |(l ^ 2)⁻¹ - 1| := by positivity
            nlinarith
        _ < 4 * π * Bw * (C0 + 1) * (ε / (4 * π * Bw * (C0 + 1))) :=
            mul_lt_mul_of_pos_left hi (by positivity)
        _ = ε := by field_simp
    have hinv_d : HasDerivAt (fun l : ℝ => (l ^ 2)⁻¹) (-2) 1 :=
      ((hasDerivAt_pow 2 (1 : ℝ)).inv (by norm_num)).congr_deriv (by norm_num)
    have htr_d : HasDerivAt (fun l : ℝ => (X l π).trace) (-2 * φ 1) 1 := by
      rw [hasDerivAt_iff_tendsto_slope]
      refine ((hasDerivAt_iff_tendsto_slope.mp hinv_d).mul
        (hφ_cont.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with l _ hl0
      simp only [slope_def_field, one_pow, inv_one, htr_diff l hl0]; ring
    have hcosh_d : HasDerivAt (fun l : ℝ => 2 * Real.cosh (S1 / l ^ 2))
        (-4 * Real.sinh S1 * S1) 1 := by
      have h1 : HasDerivAt (fun l : ℝ => S1 * (l ^ 2)⁻¹) (-2 * S1) 1 :=
        (hinv_d.const_mul S1).congr_deriv (by ring)
      have h1' : HasDerivAt (fun l : ℝ => S1 / l ^ 2) (-2 * S1) 1 := by
        simpa only [div_eq_mul_inv] using h1
      have h2 : HasDerivAt (fun l : ℝ => Real.cosh (S1 / l ^ 2)) (Real.sinh S1 * (-2 * S1)) 1 := by
        have hc := HasDerivAt.comp (1 : ℝ) (hasDerivAt_cosh_real (S1 / (1 : ℝ) ^ 2)) h1'
        simpa only [Function.comp_def, one_pow, div_one] using hc
      exact (h2.const_mul 2).congr_deriv (by ring)
    have hφ1_val : -2 * φ 1 = -4 * Real.sinh S1 * S1 +
        4 * Real.sinh S1 * ∫ u in (0 : ℝ)..π, q1 u := by
      have hint_eq : ∀ u : ℝ, -2 * (X 1 π * (adj2 (X 1 u) * Km u * X 1 u)).trace =
          -4 * Real.sinh S1 * c u + 4 * Real.sinh S1 * q1 u := by
        intro u; rw [hX1 π, hX1 u]
        have heu : Eu u ≠ 0 := Real.exp_ne_zero _
        have he1 : Eu π = Real.exp S1 := rfl
        have he1_ne : Real.exp S1 ≠ 0 := Real.exp_ne_zero _
        have htr_v : (!![(Eu π)⁻¹, (0 : ℝ); Eu π * Ju π, Eu π] *
            (adj2 !![(Eu u)⁻¹, (0 : ℝ); Eu u * Ju u, Eu u] * Km u *
              !![(Eu u)⁻¹, (0 : ℝ); Eu u * Ju u, Eu u])).trace =
            (Eu π)⁻¹ * (-c u - Eu u ^ 2 * Ju u) +
              Eu π * (-Eu u ^ 2 * Ju π + Eu u ^ 2 * Ju u + c u) := by
          simp [adj2, Km, Matrix.trace_fin_two]
          field_simp; ring
        rw [htr_v]
        have hsinh4 : 4 * Real.sinh S1 = 2 * (Real.exp S1 - (Real.exp S1)⁻¹) := by
          rw [Real.sinh_eq, Real.exp_neg]; ring
        have hden_eq : 1 - Real.exp (-2 * S1) = (Real.exp S1 ^ 2 - 1) / Real.exp S1 ^ 2 := by
          have : Real.exp (-2 * S1) = (Real.exp S1 ^ 2)⁻¹ := by
            rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
          rw [this]; field_simp [he1_ne]
        have hden2 : Real.exp S1 ^ 2 - 1 ≠ 0 := by
          have : 1 < Real.exp S1 := Real.one_lt_exp_iff.mpr hS1
          nlinarith
        dsimp only [q1]
        rw [he1, hden_eq, show -4 * Real.sinh S1 = -(4 * Real.sinh S1) by ring, hsinh4]
        generalize he : Real.exp S1 = e
        have he0 : e ≠ 0 := he ▸ he1_ne
        have he2 : e ^ 2 - 1 ≠ 0 := he ▸ hden2
        field_simp [he0, he2]; ring
      dsimp [φ]
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_congr fun u _ => hint_eq u,
        intervalIntegral.integral_add ((hc.const_mul _).intervalIntegrable 0 π)
          ((hq1c.const_mul _).intervalIntegrable 0 π),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact (htr_d.sub hcosh_d).congr_deriv (by rw [hφ1_val]; ring)
  clear hAtr hq1c; have hex_hi : ∃ l_hi : ℝ, 1 < l_hi ∧ Delta l_hi < 0 :=
    riccati_delta_neg_hi hM_pos hMc hAcont X hX0 hXd (hA_bound zero_lt_one)
  clear hAcont hA_bound; have hex_lo : ∃ l_lo : ℝ, 0 < l_lo ∧ l_lo < 1 ∧ Delta l_lo < 0 :=
    riccati_delta_neg_lo hper hc hd hc' hS1 hM_pos (by positivity) hMc hMc' X hX0 hXd
  -- Select root `ls ≠ 1` with `Delta ls = 0` and `Delta ≥ 0` between `1` and `ls`.
  have hex_root : ∃ (ls a b : ℝ), 0 < a ∧ ls ≠ 1 ∧ 1 ∈ Icc a b ∧ ls ∈ Icc a b ∧
      Delta ls = 0 ∧ ∀ l ∈ Icc a b, 0 ≤ Delta l := by
    have hsinh_pos : 0 < 4 * Real.sinh S1 := by have := sinh_pos_real hS1; positivity
    rcases lt_or_gt_of_ne hq1_int with hneg | hpos
    · obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hasDerivAt_iff_tendsto_slope.mp hDelta_deriv).eventually
          (gt_mem_nhds (mul_neg_of_pos_of_neg hsinh_pos hneg)))
      obtain ⟨l_lo, hlo0, hlo1, hDlo⟩ := hex_lo
      let S : Set ℝ := {l ∈ Ioo 0 1 | Delta l < 0}
      have hSne : S.Nonempty := ⟨l_lo, ⟨hlo0, hlo1⟩, hDlo⟩
      let r0 : ℝ := 1 - min (1 / 2) (δ / 2)
      have hr0_lt1 : r0 < 1 := by
        dsimp [r0]; linarith [lt_min one_half_pos (half_pos hδ)]
      have hr0_ub : ∀ l ∈ S, l ≤ r0 := by
        intro l hl; by_contra h; have hgt := not_le.mp h
        have hlt1 : l < 1 := hl.1.2
        have hdist : dist l 1 < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          dsimp [r0] at hgt; linarith [min_le_right (1 / 2) (δ / 2)]
        have hs0 : slope Delta 1 l < 0 := hδs ⟨hdist, hlt1.ne⟩
        rw [slope_def_field, hDelta1, sub_zero] at hs0
        have : 0 < Delta l := by
          by_contra h; exact hs0.not_ge (div_nonneg_of_nonpos (not_lt.mp h) (by linarith))
        linarith [hl.2]
      have hSbdd : BddAbove S := ⟨r0, hr0_ub⟩
      let ls : ℝ := sSup S
      have hls_pos : 0 < ls := lt_of_lt_of_le hlo0 (le_csSup hSbdd ⟨⟨hlo0, hlo1⟩, hDlo⟩)
      have hls_lt1 : ls < 1 := lt_of_le_of_lt (csSup_le hSne hr0_ub) hr0_lt1
      have hge0 : ∀ l ∈ Ioc ls 1, 0 ≤ Delta l := fun l hl => by
        rcases eq_or_lt_of_le hl.2 with rfl | hlt
        · simp [hDelta1]
        · by_contra h; exact hl.1.not_ge (le_csSup hSbdd ⟨⟨hls_pos.trans hl.1, hlt⟩, not_le.mp h⟩)
      have hDls_ge : 0 ≤ Delta ls := by
        by_contra h; have hlt0 := not_le.mp h
        obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.mp
          ((hDelta_cont.continuousAt (Ioi_mem_nhds hls_pos)).eventually (gt_mem_nhds hlt0))
        let l' : ℝ := min ((ls + 1) / 2) (ls + η / 2)
        have hDl' : Delta l' < 0 := hηs (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_min (by linarith) (by linarith)))]
          linarith [min_le_right ((ls + 1) / 2) (ls + η / 2)])
        linarith [hge0 l' ⟨lt_min (by linarith) (by linarith),
          (min_le_left _ _).trans (by linarith)⟩]
      have hDls_le : Delta ls ≤ 0 := by
        by_contra h; have hgt0 := not_le.mp h
        obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.mp
          ((hDelta_cont.continuousAt (Ioi_mem_nhds hls_pos)).eventually (lt_mem_nhds hgt0))
        obtain ⟨l', hl'S, hl'gt⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self ls (half_pos hη))
        have : 0 < Delta l' := hηs (by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [le_csSup hSbdd hl'S])]; linarith)
        linarith [hl'S.2]
      refine ⟨ls, ls, 1, hls_pos, hls_lt1.ne, ⟨hls_lt1.le, le_rfl⟩, ⟨le_rfl, hls_lt1.le⟩,
        le_antisymm hDls_le hDls_ge, fun l hl => ?_⟩
      exact (eq_or_lt_of_le hl.1).elim (fun h => h ▸ hDls_ge) (fun hlt => hge0 l ⟨hlt, hl.2⟩)
    · obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hasDerivAt_iff_tendsto_slope.mp hDelta_deriv).eventually
          (lt_mem_nhds (mul_pos hsinh_pos hpos)))
      obtain ⟨l_hi, hhi1, hDhi⟩ := hex_hi
      let S : Set ℝ := {l : ℝ | 1 < l ∧ Delta l < 0}
      have hSne : S.Nonempty := ⟨l_hi, hhi1, hDhi⟩
      let r0 : ℝ := 1 + δ / 2
      have hr0_lb : ∀ l ∈ S, r0 ≤ l := by
        intro l hl; by_contra h; have hlt := not_le.mp h
        have hdist : dist l 1 < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith [hl.1])]; dsimp [r0] at hlt; linarith
        have hs0 : 0 < slope Delta 1 l := hδs ⟨hdist, hl.1.ne'⟩
        rw [slope_def_field, hDelta1, sub_zero, div_pos_iff_of_pos_right (by linarith [hl.1])]
          at hs0
        linarith [hl.2]
      have hSbdd : BddBelow S := ⟨r0, hr0_lb⟩
      let ls : ℝ := sInf S
      have hls1 : 1 < ls := lt_of_lt_of_le (by dsimp [r0]; linarith) (le_csInf hSne hr0_lb)
      have hls_pos : 0 < ls := zero_lt_one.trans hls1
      have hge0 : ∀ l ∈ Ico 1 ls, 0 ≤ Delta l := fun l hl => by
        rcases eq_or_lt_of_le hl.1 with rfl | hgt
        · simp [hDelta1]
        · by_contra h; exact hl.2.not_ge (csInf_le hSbdd ⟨hgt, not_le.mp h⟩)
      have hDls_ge : 0 ≤ Delta ls := by
        by_contra h; have hlt0 := not_le.mp h
        obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.mp
          ((hDelta_cont.continuousAt (Ioi_mem_nhds hls_pos)).eventually (gt_mem_nhds hlt0))
        let l' : ℝ := max ((1 + ls) / 2) (ls - η / 2)
        have hDl' : Delta l' < 0 := hηs (by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (max_lt (by linarith) (by linarith)))]
          linarith [le_max_right ((1 + ls) / 2) (ls - η / 2)])
        linarith [hge0 l' ⟨(by linarith : 1 ≤ (1 + ls) / 2).trans (le_max_left _ _),
          max_lt (by linarith) (by linarith)⟩]
      have hDls_le : Delta ls ≤ 0 := by
        by_contra h; have hgt0 := not_le.mp h
        obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.mp
          ((hDelta_cont.continuousAt (Ioi_mem_nhds hls_pos)).eventually (lt_mem_nhds hgt0))
        obtain ⟨l', hl'S, hl'lt⟩ :=
          exists_lt_of_csInf_lt hSne (lt_add_of_pos_right ls (half_pos hη))
        have : 0 < Delta l' := hηs (by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [csInf_le hSbdd hl'S])]; linarith)
        linarith [hl'S.2]
      refine ⟨ls, 1, ls, zero_lt_one, hls1.ne', ⟨le_rfl, hls1.le⟩, ⟨hls1.le, le_rfl⟩,
        le_antisymm hDls_le hDls_ge, fun l hl => ?_⟩
      exact (eq_or_lt_of_le hl.2).elim (fun h => h.symm ▸ hDls_ge) (fun hlt => hge0 l ⟨hl.1, hlt⟩)
  obtain ⟨ls, a, b, ha_pos, hls_ne1, h1_ab, hls_ab, hDls, hDab⟩ := hex_root
  exact riccati_clopen_finish hper hc rfl hS1 hq_lt_c X hX0 hXd hXdet hXfloq hX_joint
    Eu Ju (fun _ => rfl) hX1 hden_pos ha_pos hls_ne1 h1_ab hls_ab hDls hDab

/-- Smooth case of the sharp circle-cotangent inequality. -/
private lemma circle_cotangent_smooth {c c' : ℝ → ℝ} {H : ℝ} (hH : 0 < H)
    (hper : ∀ u, c (u + π) = c u) (hd : ∀ u, HasDerivAt c (c' u) u) (hc' : Continuous c')
    (hstrict : ∀ u, c' u < 1 + c u ^ 2)
    (hcot : ∀ u v, 0 < v - u → v - u < π →
      let q := Real.cos (v - u) / Real.sin (v - u)
      (c u - q) * (c v + q) ≤ H ^ 2 * (1 + q ^ 2)) :
    ∫ u in (0 : ℝ)..π, c u ≤ π * H := by
  by_cases hS1 : ∫ u in (0 : ℝ)..π, c u ≤ 0
  · exact hS1.trans (by positivity)
  have hS1_pos : 0 < ∫ u in (0 : ℝ)..π, c u := lt_of_not_ge hS1
  have hc : Continuous c := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  obtain ⟨ls, q, q', hls, hqp, hqd, hq'c, hq0, hqlt, hqode⟩ :=
    periodic_riccati_exists hper hd hc' hstrict hS1_pos
  have hqc : Continuous q := continuous_iff_continuousAt.mpr fun u => (hqd u).continuousAt
  let σ : ℝ → ℝ := fun u => u + arccot (q u)
  let σ' : ℝ → ℝ := fun u => 1 - q' u / (1 + q u ^ 2)
  have hσd : ∀ u, HasDerivAt σ (σ' u) u := fun u =>
    ((hasDerivAt_id u).add ((hasDerivAt_arccot (q u)).comp u (hqd u))).congr_deriv
      (by dsimp [σ']; ring)
  have hσ'_eq : ∀ u, σ' u = (c u - q u) ^ 2 / (ls ^ 2 * (1 + q u ^ 2)) := fun u => by
    dsimp [σ']; rw [hqode u]
    have : 1 + q u ^ 2 ≠ 0 := by positivity
    have : ls ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hpt : ∀ u, c (σ u) * σ' u + q u - q u * q' u / (1 + q u ^ 2) ≤
      H ^ 2 / ls ^ 2 * (c u - q u) := by
    intro u
    have h1 : 0 < σ u - u := by simpa [σ] using arccot_pos (q u)
    have h2 : σ u - u < π := by simpa [σ] using arccot_lt_pi (q u)
    have hq_cot : Real.cos (σ u - u) / Real.sin (σ u - u) = q u := by
      simpa [σ] using cot_arccot (q u)
    have hc_ineq := hcot u (σ u) h1 h2; dsimp only at hc_ineq; rw [hq_cot] at hc_ineq
    have hpos : 0 < (c u - q u) / (ls ^ 2 * (1 + q u ^ 2)) :=
      div_pos (sub_pos.mpr (hqlt u)) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hc_ineq hpos.le
    have hlhs : (c u - q u) * (c (σ u) + q u) * ((c u - q u) / (ls ^ 2 * (1 + q u ^ 2))) =
        c (σ u) * σ' u + q u - q u * q' u / (1 + q u ^ 2) := by
      calc (c u - q u) * (c (σ u) + q u) * ((c u - q u) / (ls ^ 2 * (1 + q u ^ 2)))
          = (c (σ u) + q u) * ((c u - q u) ^ 2 / (ls ^ 2 * (1 + q u ^ 2))) := by ring
        _ = (c (σ u) + q u) * σ' u := by rw [← hσ'_eq u]
        _ = c (σ u) * σ' u + q u - q u * q' u / (1 + q u ^ 2) := by dsimp [σ']; ring
    have hrhs : H ^ 2 * (1 + q u ^ 2) * ((c u - q u) / (ls ^ 2 * (1 + q u ^ 2))) =
        H ^ 2 / ls ^ 2 * (c u - q u) := by
      have : 1 + q u ^ 2 ≠ 0 := by positivity
      have : ls ^ 2 ≠ 0 := by positivity
      field_simp
    rwa [hlhs, hrhs] at hmul
  have hσ'c : Continuous σ' :=
    continuous_const.sub (hq'c.div (by fun_prop) fun u => by positivity)
  have hσc : Continuous σ := continuous_iff_continuousAt.mpr fun u => (hσd u).continuousAt
  have hint_cσ : ∫ u in (0 : ℝ)..π, c (σ u) * σ' u = ∫ u in (0 : ℝ)..π, c u := by
    have hsub := intervalIntegral.integral_comp_mul_deriv'
      (fun u _ => hσd u) hσ'c.continuousOn hc.continuousOn (a := 0) (b := π)
    have hσp : σ π = σ 0 + π := by
      have := hqp 0; rw [zero_add] at this; dsimp [σ]; rw [this]; ring
    dsimp only [Function.comp_def] at hsub; rw [hsub, hσp]
    exact periodic_pi_integral hper (fun a b => hc.intervalIntegrable a b) (σ 0)
  have hint_log : ∫ u in (0 : ℝ)..π, q u * q' u / (1 + q u ^ 2) = 0 := by
    let G : ℝ → ℝ := fun u => 2⁻¹ * Real.log (1 + q u ^ 2)
    have hGd : ∀ u ∈ uIcc 0 π, HasDerivAt G (q u * q' u / (1 + q u ^ 2)) u := fun u _ => by
      have h1 : HasDerivAt (fun t => 1 + q t ^ 2) (2 * q u * q' u) u :=
        (((hqd u).pow 2).const_add 1).congr_deriv (by ring)
      exact ((h1.log (by positivity)).const_mul (2⁻¹ : ℝ)).congr_deriv (by field_simp)
    have hgc_log : Continuous fun u => q u * q' u / (1 + q u ^ 2) :=
      (hqc.mul hq'c).div (by fun_prop) fun u => by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd (hgc_log.intervalIntegrable 0 π)]
    have := hqp 0; rw [zero_add] at this; simp [G, this]
  have i1 : IntervalIntegrable (fun u => c (σ u) * σ' u) volume 0 π :=
    ((hc.comp hσc).mul hσ'c).intervalIntegrable 0 π
  have i2 : IntervalIntegrable q volume 0 π := hqc.intervalIntegrable 0 π
  have i3 : IntervalIntegrable (fun u => q u * q' u / (1 + q u ^ 2)) volume 0 π :=
    ((hqc.mul hq'c).div (by fun_prop) fun u => by positivity).intervalIntegrable 0 π
  have hint_ineq := intervalIntegral.integral_mono_on Real.pi_pos.le ((i1.add i2).sub i3)
    (((hc.intervalIntegrable 0 π).sub i2).const_mul (H ^ 2 / ls ^ 2)) fun u _ => hpt u
  rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    hint_cσ, hq0, hint_log, add_zero, sub_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hc.intervalIntegrable 0 π) i2, hq0, sub_zero] at hint_ineq
  have hls_le_H : ls ≤ H := by
    have h1 : 1 ≤ H ^ 2 / ls ^ 2 := le_of_mul_le_mul_right (by simpa using hint_ineq) hS1_pos
    have h2 : ls ^ 2 ≤ H ^ 2 := (one_le_div (sq_pos_of_pos hls)).mp h1
    nlinarith
  let ψ : ℝ → ℝ := fun u => Real.exp (-(∫ t in (0 : ℝ)..u, q t))
  let ψ' : ℝ → ℝ := fun u => -q u * ψ u
  let ψ'' : ℝ → ℝ := fun u => (q u ^ 2 - q' u) * ψ u
  have hψ_per : ∀ u, ψ (u + π) = ψ u := fun u => by
    dsimp [ψ]; congr 2
    rw [← intervalIntegral.integral_add_adjacent_intervals (hqc.intervalIntegrable 0 u)
      (hqc.intervalIntegrable u (u + π))]
    have h1 : ∫ t in u..(u + π), q t = ∫ t in (0 : ℝ)..π, q t := by
      exact periodic_pi_integral hqp (fun a b => hqc.intervalIntegrable a b) u
    rw [h1, hq0, add_zero]
  have hψ_pos : ∀ u, 0 < ψ u := fun _ => Real.exp_pos _
  have hψd1 : ∀ u, HasDerivAt ψ (ψ' u) u := fun u =>
    (intervalIntegral.integral_hasDerivAt_right (hqc.intervalIntegrable 0 u)
      (hqc.stronglyMeasurableAtFilter volume (𝓝 u)) hqc.continuousAt).neg.exp.congr_deriv
      (by dsimp [ψ', ψ]; ring)
  have hψd2 : ∀ u, HasDerivAt ψ' (ψ'' u) u := fun u =>
    ((hqd u).neg.mul (hψd1 u)).congr_deriv (by dsimp [ψ'', ψ']; ring)
  have hψ_cont2 : Continuous ψ'' := by
    have : Continuous ψ := continuous_iff_continuousAt.mpr fun u => (hψd1 u).continuousAt
    dsimp [ψ'']; fun_prop
  have hψ_curv : ∀ u, 0 < ψ u + ψ'' u := fun u => by
    have heq : ψ u + ψ'' u = ψ u * ((c u - q u) ^ 2 / ls ^ 2) := by
      dsimp [ψ'']; rw [hqode u]; ring
    rw [heq]; exact mul_pos (hψ_pos u)
      (div_pos (sq_pos_of_pos (sub_pos.mpr (hqlt u))) (sq_pos_of_pos hls))
  have hep := ermakov_pinney_integral_le_pi hψ_per hψ_pos hψd1 hψd2 hψ_cont2 hψ_curv
  have hsqrt_eq : ∀ u, √(1 + ψ'' u / ψ u) = (c u - q u) / ls := fun u => by
    have h1 : 1 + ψ'' u / ψ u = ((c u - q u) / ls) ^ 2 := by
      dsimp [ψ'']; rw [mul_div_cancel_right₀ _ (hψ_pos u).ne', hqode u]; ring
    rw [h1, Real.sqrt_sq (div_pos (sub_pos.mpr (hqlt u)) hls).le]
  simp_rw [hsqrt_eq, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hc.intervalIntegrable 0 π) i2, hq0, sub_zero] at hep
  exact ((div_le_iff₀ hls).mp hep).trans (mul_le_mul_of_nonneg_left hls_le_H Real.pi_pos.le)

/-- Bounded measurable `π`-periodic majorant version of the circle-cotangent inequality, via the
running infimum `ft(u) = inf_{w ≥ u} (w + arccot(c(w)))` and iterated Steklov smoothing. -/
private lemma circle_cotangent_steklov {c ft : ℝ → ℝ} {H M δ : ℝ}
    (hH : 0 < H) (hM : 0 < M) (hδ_pos : 0 < δ) (hδ_half : δ < π / 2)
    (hft_mono : Monotone ft) (hft_lo : ∀ u, u + δ ≤ ft u) (hft_hi : ∀ u, ft u ≤ u + π - δ)
    (hft_per : ∀ u, ft (u + π) = ft u + π)
    (hct_ge : ∀ u, c u ≤ Real.cos (ft u - u) / Real.sin (ft u - u))
    (hct_bdd : ∀ u, |Real.cos (ft u - u) / Real.sin (ft u - u)| ≤ M)
    (hct_per : ∀ u, Real.cos (ft (u + π) - (u + π)) / Real.sin (ft (u + π) - (u + π)) =
      Real.cos (ft u - u) / Real.sin (ft u - u))
    (hct_meas : Measurable fun u => Real.cos (ft u - u) / Real.sin (ft u - u))
    (hct_cot : ∀ u v, 0 < v - u → v - u < π →
      let q := Real.cos (v - u) / Real.sin (v - u)
      (Real.cos (ft u - u) / Real.sin (ft u - u) - q) *
        (Real.cos (ft v - v) / Real.sin (ft v - v) + q) ≤ H ^ 2 * (1 + q ^ 2)) :
    ∃ ct : ℝ → ℝ, (∀ u, c u ≤ ct u) ∧ (∀ u, |ct u| ≤ M) ∧ (∀ u, ct (u + π) = ct u) ∧
      Measurable ct ∧ ∫ u in (0 : ℝ)..π, ct u ≤ π * H := by
  let ct : ℝ → ℝ := fun u => Real.cos (ft u - u) / Real.sin (ft u - u)
  -- Iterated Steklov smoothing of `ft`.
  have hft_int : ∀ a b, IntervalIntegrable ft volume a b := fun _ _ => hft_mono.intervalIntegrable
  let Lcot : ℝ := (Real.sin (δ / 2) ^ 2)⁻¹
  let Ccot : ℝ := Lcot * (π + 2)
  have hLcot_pos : 0 < Lcot := inv_pos.mpr
    (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (half_pos hδ_pos) (by linarith)))
  have hCcot_pos : 0 < Ccot := by positivity
  have hcot_lip : ∀ a b : ℝ, a ∈ Icc δ (π - δ) → b ∈ Icc δ (π - δ) →
      |Real.cos a / Real.sin a - Real.cos b / Real.sin b| ≤ Lcot * |b - a| := by
    intro a b ha hb
    have hsd := Real.sin_pos_of_pos_of_lt_pi (half_pos hδ_pos) (by linarith)
    have hsa := sin_ge_of_mem_Icc (half_pos hδ_pos) (by linarith)
      (show a ∈ Icc (δ / 2) (π - δ / 2) from ⟨by linarith [ha.1], by linarith [ha.2]⟩)
    have hsb := sin_ge_of_mem_Icc (half_pos hδ_pos) (by linarith)
      (show b ∈ Icc (δ / 2) (π - δ / 2) from ⟨by linarith [hb.1], by linarith [hb.2]⟩)
    have hpa := lt_of_lt_of_le hsd hsa; have hpb := lt_of_lt_of_le hsd hsb
    rw [cot_sub_cot hpa.ne' hpb.ne', abs_div, abs_mul, abs_of_pos hpa, abs_of_pos hpb]
    calc |Real.sin (b - a)| / (Real.sin a * Real.sin b)
        ≤ |b - a| / (Real.sin a * Real.sin b) :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_abs) (by positivity)
      _ ≤ |b - a| / Real.sin (δ / 2) ^ 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hsd)
            (by rw [sq]; exact mul_le_mul hsa hsb hsd.le hpa.le)
      _ = Lcot * |b - a| := by dsimp [Lcot]; ring
  have hbound_h : ∀ h : ℝ, 0 < h → h < 1 / 2 →
      (∫ u in (0 : ℝ)..π, ct u) - π * Ccot * h ≤
        π * √(H ^ 2 + 2 * Ccot * M * h + Ccot ^ 2 * h ^ 2) := by
    intro h hh0 hh1
    have hlin_avg : ∀ (u r : ℝ), 0 < r → (2 * r)⁻¹ * ∫ s in (u - r)..(u + r), s = u := by
      intro u r hr; rw [integral_id]; field_simp; ring
    let g1 : ℝ → ℝ := fun u => (2 * h)⁻¹ * ∫ s in (u - h)..(u + h), ft s
    have hg1_cont : Continuous g1 := by
      have hp : Continuous fun x => ∫ s in (0 : ℝ)..x, ft s :=
        intervalIntegral.continuous_primitive hft_int 0
      have heq : g1 = fun u => (2 * h)⁻¹ *
          ((∫ s in (0 : ℝ)..(u + h), ft s) - ∫ s in (0 : ℝ)..(u - h), ft s) := by
        ext u; dsimp [g1]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hft_int 0 (u - h))
          (hft_int (u - h) (u + h))]; ring
      rw [heq]; fun_prop
    have hg1_mono : Monotone g1 := by
      intro u1 u2 h12; dsimp [g1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := intervalIntegral.integral_comp_add_right ft (u1 - h) (a := 0) (b := 2 * h)
      have h2 := intervalIntegral.integral_comp_add_right ft (u2 - h) (a := 0) (b := 2 * h)
      simp only [zero_add, show 2 * h + (u1 - h) = u1 + h by ring,
        show 2 * h + (u2 - h) = u2 + h by ring] at h1 h2
      rw [← h1, ← h2]
      exact intervalIntegral.integral_mono_on (by linarith)
        (hft_mono.comp fun _ _ hab => add_le_add_left hab _).intervalIntegrable
        (hft_mono.comp fun _ _ hab => add_le_add_left hab _).intervalIntegrable
        fun s _ => hft_mono (by linarith)
    have hg1_per : ∀ u, g1 (u + π) = g1 u + π := fun u => by
      dsimp [g1]
      have hc1 := intervalIntegral.integral_comp_add_right ft π (a := u - h) (b := u + h)
      rw [show u - h + π = u + π - h by ring, show u + h + π = u + π + h by ring] at hc1
      rw [← hc1, intervalIntegral.integral_congr fun s _ => hft_per s,
        intervalIntegral.integral_add (hft_int _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      field_simp; ring
    have hg1_bounds : ∀ u, u + δ ≤ g1 u ∧ g1 u ≤ u + π - δ ∧
        ft (u - h) ≤ g1 u ∧ g1 u ≤ ft (u + h) := by
      intro u
      have hadd_c : ∀ α : ℝ, (2 * h)⁻¹ * ∫ s in (u - h)..(u + h), (s + α) = u + α := fun α => by
        rw [intervalIntegral.integral_add (continuous_id'.intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_add,
          hlin_avg u h hh0]; field_simp; ring
      have hle_uh : u - h ≤ u + h := by linarith
      have hlo := intervalIntegral.integral_mono_on hle_uh
        ((by fun_prop : Continuous fun s => s + δ).intervalIntegrable _ _) (hft_int _ _)
        fun s _ => hft_lo s
      have hhi := intervalIntegral.integral_mono_on hle_uh (hft_int _ _)
        ((by fun_prop : Continuous fun s => s + (π - δ)).intervalIntegrable _ _)
        fun s _ => show ft s ≤ s + (π - δ) by linarith [hft_hi s]
      have hml := intervalIntegral.integral_mono_on hle_uh
        (intervalIntegrable_const (c := ft (u - h)))
        (hft_int _ _) fun s hs => hft_mono hs.1
      have hmh := intervalIntegral.integral_mono_on hle_uh (hft_int _ _)
        (intervalIntegrable_const (c := ft (u + h))) fun s hs => hft_mono hs.2
      have hne : 2 * h ≠ 0 := by positivity
      refine ⟨by rw [← hadd_c δ]; exact mul_le_mul_of_nonneg_left hlo (by positivity), ?_, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left hhi (show 0 ≤ (2 * h)⁻¹ by positivity)
        rw [hadd_c (π - δ)] at this; linarith
      · have := mul_le_mul_of_nonneg_left hml (show 0 ≤ (2 * h)⁻¹ by positivity)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        rwa [show u + h - (u - h) = 2 * h by ring, ← mul_assoc, inv_mul_cancel₀ hne,
          one_mul] at this
      · have := mul_le_mul_of_nonneg_left hmh (show 0 ≤ (2 * h)⁻¹ by positivity)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        rwa [show u + h - (u - h) = 2 * h by ring, ← mul_assoc, inv_mul_cancel₀ hne,
          one_mul] at this
    let stek : ℝ → ℝ → ℝ := fun r u => (2 * r)⁻¹ * ∫ s in (u - r)..(u + r), g1 s
    have hstek_d : ∀ r > 0, ∀ u,
        HasDerivAt (stek r) ((2 * r)⁻¹ * (g1 (u + r) - g1 (u - r))) u := by
      intro r _ u
      have hd1 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..(x + r), g1 s) (g1 (u + r)) u :=
        ((intervalIntegral.integral_hasDerivAt_right (hg1_cont.intervalIntegrable _ _)
          (hg1_cont.stronglyMeasurableAtFilter volume _) hg1_cont.continuousAt).comp u
          ((hasDerivAt_id u).add_const r)).congr_deriv (by simp)
      have hd2 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..(x - r), g1 s) (g1 (u - r)) u :=
        ((intervalIntegral.integral_hasDerivAt_right (hg1_cont.intervalIntegrable _ _)
          (hg1_cont.stronglyMeasurableAtFilter volume _) hg1_cont.continuousAt).comp u
          ((hasDerivAt_id u).sub_const r)).congr_deriv (by simp)
      have heq : stek r = fun x => (2 * r)⁻¹ *
          ((∫ s in (0 : ℝ)..(x + r), g1 s) - ∫ s in (0 : ℝ)..(x - r), g1 s) := by
        ext x; dsimp [stek]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg1_cont.intervalIntegrable 0 (x - r))
          (hg1_cont.intervalIntegrable (x - r) (x + r))]; ring
      rw [heq]; exact (hd1.sub hd2).const_mul (2 * r)⁻¹
    have hstek_per : ∀ r > 0, ∀ u, stek r (u + π) = stek r u + π := by
      intro r hr u; dsimp [stek]
      have hc1 := intervalIntegral.integral_comp_add_right g1 π (a := u - r) (b := u + r)
      rw [show u - r + π = u + π - r by ring, show u + r + π = u + π + r by ring] at hc1
      rw [← hc1, intervalIntegral.integral_congr fun s _ => hg1_per s,
        intervalIntegral.integral_add (hg1_cont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      field_simp; ring
    have hstek_b : ∀ r > 0, ∀ u, u + δ ≤ stek r u ∧ stek r u ≤ u + π - δ := by
      intro r hr u
      have hadd_c : ∀ α : ℝ, (2 * r)⁻¹ * ∫ s in (u - r)..(u + r), (s + α) = u + α := fun α => by
        rw [intervalIntegral.integral_add (continuous_id'.intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_add,
          hlin_avg u r hr]; field_simp; ring
      have hle_ur : u - r ≤ u + r := by linarith
      have hlo := intervalIntegral.integral_mono_on (μ := volume) hle_ur
        ((by fun_prop : Continuous fun s => s + δ).intervalIntegrable _ _)
        (hg1_cont.intervalIntegrable _ _) fun s _ => (hg1_bounds s).1
      have hhi := intervalIntegral.integral_mono_on (μ := volume) hle_ur
        (hg1_cont.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun s => s + (π - δ)).intervalIntegrable _ _)
        fun s _ => show g1 s ≤ s + (π - δ) by linarith [(hg1_bounds s).2.1]
      refine ⟨by rw [← hadd_c δ]; exact mul_le_mul_of_nonneg_left hlo (by positivity), ?_⟩
      have := mul_le_mul_of_nonneg_left hhi (show 0 ≤ (2 * r)⁻¹ by positivity)
      rw [hadd_c (π - δ)] at this; linarith
    have hg2_ft : ∀ u, ft (u - 2 * h) ≤ stek h u ∧ stek h u ≤ ft (u + 2 * h) := by
      intro u
      have hle_uh : u - h ≤ u + h := by linarith
      have h1 := intervalIntegral.integral_mono_on (μ := volume) hle_uh intervalIntegrable_const
        (hg1_cont.intervalIntegrable _ _)
        fun s hs =>
          (hft_mono (show u - 2 * h ≤ s - h by linarith [hs.1])).trans (hg1_bounds s).2.2.1
      have h2 := intervalIntegral.integral_mono_on (μ := volume) hle_uh
        (hg1_cont.intervalIntegrable _ _) intervalIntegrable_const
        fun s hs =>
          (hg1_bounds s).2.2.2.trans (hft_mono (show s + h ≤ u + 2 * h by linarith [hs.2]))
      have hne : 2 * h ≠ 0 := by positivity
      refine ⟨?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 * h)⁻¹ by positivity)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        rwa [show u + h - (u - h) = 2 * h by ring, ← mul_assoc, inv_mul_cancel₀ hne,
          one_mul] at this
      · have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2 * h)⁻¹ by positivity)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        rwa [show u + h - (u - h) = 2 * h by ring, ← mul_assoc, inv_mul_cancel₀ hne,
          one_mul] at this
    let fh : ℝ → ℝ := fun u => (1 - h) * stek h u + h * stek (π / 2) u
    let fh' : ℝ → ℝ := fun u => (1 - h) * ((2 * h)⁻¹ * (g1 (u + h) - g1 (u - h))) + h
    have hfhd : ∀ u, HasDerivAt fh (fh' u) u := fun u => by
      have hd2 := hstek_d (π / 2) (half_pos Real.pi_pos) u
      have heq : (2 * (π / 2))⁻¹ * (g1 (u + π / 2) - g1 (u - π / 2)) = 1 := by
        have := hg1_per (u - π / 2)
        rw [show u - π / 2 + π = u + π / 2 by ring] at this
        rw [this]; field_simp; ring
      rw [heq] at hd2
      exact (((hstek_d h hh0 u).const_mul (1 - h)).add (hd2.const_mul h)).congr_deriv
        (by dsimp [fh']; ring)
    have hfh'_pos : ∀ u, 0 < fh' u := fun u => by
      have : 0 ≤ (1 - h) * ((2 * h)⁻¹ * (g1 (u + h) - g1 (u - h))) :=
        mul_nonneg (by linarith) (mul_nonneg (by positivity)
          (sub_nonneg.mpr (hg1_mono (by linarith))))
      dsimp [fh']; linarith
    have hfh_per : ∀ u, fh (u + π) = fh u + π := fun u => by
      dsimp [fh]; rw [hstek_per h hh0 u, hstek_per (π / 2) (half_pos Real.pi_pos) u]; ring
    have hfh_Icc : ∀ u, fh u - u ∈ Icc δ (π - δ) := fun u => by
      have b1 := hstek_b h hh0 u; have b2 := hstek_b (π / 2) (half_pos Real.pi_pos) u
      dsimp [fh]; constructor <;> nlinarith
    have hfh_sand : ∀ u, ft (u - 2 * h) - π * h ≤ fh u ∧ fh u ≤ ft (u + 2 * h) + π * h := by
      intro u
      have b1 := hstek_b h hh0 u; have b2 := hstek_b (π / 2) (half_pos Real.pi_pos) u
      have g2 := hg2_ft u
      have heq : fh u = stek h u + h * (stek (π / 2) u - stek h u) := by dsimp [fh]; ring
      rw [heq]; constructor <;> nlinarith
    let ch : ℝ → ℝ := fun u => Real.cos (fh u - u) / Real.sin (fh u - u)
    let ch' : ℝ → ℝ := fun u => -(1 + ch u ^ 2) * (fh' u - 1)
    have hch_per : ∀ u, ch (u + π) = ch u := fun u => by
      dsimp [ch]; rw [hfh_per u, show fh u + π - (u + π) = fh u - u by ring]
    have hchd : ∀ u, HasDerivAt ch (ch' u) u := fun u =>
      (hasDerivAt_cot (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hfh_Icc u).1])
        (by linarith [(hfh_Icc u).2])).ne').comp u ((hfhd u).sub (hasDerivAt_id u))
    have hch'c : Continuous ch' := by
      have : Continuous ch := continuous_iff_continuousAt.mpr fun u => (hchd u).continuousAt
      have : Continuous fh' := by dsimp [fh']; fun_prop
      dsimp [ch']; fun_prop
    have hch_strict : ∀ u, ch' u < 1 + ch u ^ 2 := fun u => by
      have : 0 < (1 + ch u ^ 2) * fh' u := mul_pos (by positivity) (hfh'_pos u)
      dsimp [ch']; linarith
    have hch_upper : ∀ u, ch u ≤ ct (u - 2 * h) + Ccot * h := fun u => by
      have ha1 : fh u - u ∈ Icc δ (π - δ) := hfh_Icc u
      have ha2 : ft (u - 2 * h) - (u - 2 * h) ∈ Icc δ (π - δ) :=
        ⟨by linarith [hft_lo (u - 2 * h)], by linarith [hft_hi (u - 2 * h)]⟩
      rcases le_total (ft (u - 2 * h) - (u - 2 * h)) (fh u - u) with hle | hle
      · linarith [cot_strictAntiOn.antitoneOn ⟨by linarith [ha2.1], by linarith [ha2.2]⟩
          ⟨by linarith [ha1.1], by linarith [ha1.2]⟩ hle, mul_pos hCcot_pos hh0]
      · have hlip := hcot_lip _ _ ha1 ha2
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlip
        have hgap : ft (u - 2 * h) - (u - 2 * h) - (fh u - u) ≤ (π + 2) * h := by
          linarith [(hfh_sand u).1]
        have h1 : ch u - ct (u - 2 * h) ≤ Lcot * ((π + 2) * h) :=
          ((le_abs_self _).trans hlip).trans (mul_le_mul_of_nonneg_left hgap hLcot_pos.le)
        dsimp [Ccot]; linarith
    have hch_lower : ∀ u, ct (u + 2 * h) - Ccot * h ≤ ch u := fun u => by
      have ha1 : fh u - u ∈ Icc δ (π - δ) := hfh_Icc u
      have ha3 : ft (u + 2 * h) - (u + 2 * h) ∈ Icc δ (π - δ) :=
        ⟨by linarith [hft_lo (u + 2 * h)], by linarith [hft_hi (u + 2 * h)]⟩
      rcases le_total (fh u - u) (ft (u + 2 * h) - (u + 2 * h)) with hle | hle
      · linarith [cot_strictAntiOn.antitoneOn ⟨by linarith [ha1.1], by linarith [ha1.2]⟩
          ⟨by linarith [ha3.1], by linarith [ha3.2]⟩ hle, mul_pos hCcot_pos hh0]
      · have hlip := hcot_lip _ _ ha3 ha1
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlip
        have hgap : fh u - u - (ft (u + 2 * h) - (u + 2 * h)) ≤ (π + 2) * h := by
          linarith [(hfh_sand u).2]
        have h1 : ct (u + 2 * h) - ch u ≤ Lcot * ((π + 2) * h) :=
          ((le_abs_self _).trans hlip).trans (mul_le_mul_of_nonneg_left hgap hLcot_pos.le)
        dsimp [Ccot]; linarith
    let Hh : ℝ := √(H ^ 2 + 2 * Ccot * M * h + Ccot ^ 2 * h ^ 2)
    have hHh_pos : 0 < Hh := Real.sqrt_pos.mpr (by positivity)
    have hHh_sq : Hh ^ 2 = H ^ 2 + 2 * Ccot * M * h + Ccot ^ 2 * h ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hch_cot : ∀ u v, 0 < v - u → v - u < π →
        let q := Real.cos (v - u) / Real.sin (v - u)
        (ch u - q) * (ch v + q) ≤ Hh ^ 2 * (1 + q ^ 2) := by
      intro u v huv0 huvπ q
      have hq_def : q = Real.cos (v - u) / Real.sin (v - u) := rfl
      rw [hHh_sq]
      by_cases h1 : q < ch u
      · by_cases h2 : -q < ch v
        · have u1 := hch_upper u; have u2 := hch_upper v
          have hprod : (ch u - q) * (ch v + q) ≤
              (ct (u - 2 * h) - q) * (ct (v - 2 * h) + q) +
                Ccot * h * (ct (u - 2 * h) + ct (v - 2 * h)) + Ccot ^ 2 * h ^ 2 :=
            (mul_le_mul (show ch u - q ≤ ct (u - 2 * h) - q + Ccot * h by linarith)
              (show ch v + q ≤ ct (v - 2 * h) + q + Ccot * h by linarith)
              (by linarith) (by linarith)).trans_eq (by ring)
          have hbase : (ct (u - 2 * h) - q) * (ct (v - 2 * h) + q) ≤ H ^ 2 * (1 + q ^ 2) := by
            simpa [show v - 2 * h - (u - 2 * h) = v - u by ring, ← hq_def] using
              hct_cot (u - 2 * h) (v - 2 * h) (by linarith) (by linarith)
          have hsum : Ccot * h * (ct (u - 2 * h) + ct (v - 2 * h)) ≤ 2 * Ccot * M * h := by
            have hs : ct (u - 2 * h) + ct (v - 2 * h) ≤ 2 * M := by
              linarith [(abs_le.mp (hct_bdd (u - 2 * h))).2, (abs_le.mp (hct_bdd (v - 2 * h))).2]
            exact (mul_le_mul_of_nonneg_left hs (mul_pos hCcot_pos hh0).le).trans_eq (by ring)
          have hrem : 0 ≤ (2 * Ccot * M * h + Ccot ^ 2 * h ^ 2) * q ^ 2 :=
            mul_nonneg (by positivity) (sq_nonneg q)
          linarith
        · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans
            (mul_nonneg (by positivity) (by positivity))
      · by_cases h2 : ch v < -q
        · have u1 := hch_lower u; have u2 := hch_lower v
          have hprod : (ch u - q) * (ch v + q) ≤
              (ct (u + 2 * h) - q) * (ct (v + 2 * h) + q) +
                Ccot * h * (-ct (u + 2 * h) - ct (v + 2 * h)) + Ccot ^ 2 * h ^ 2 :=
            (show (ch u - q) * (ch v + q) = (q - ch u) * (-q - ch v) by ring).trans_le
              ((mul_le_mul (show q - ch u ≤ q - ct (u + 2 * h) + Ccot * h by linarith)
                (show -q - ch v ≤ -q - ct (v + 2 * h) + Ccot * h by linarith)
                (by linarith) (by linarith)).trans_eq (by ring))
          have hbase : (ct (u + 2 * h) - q) * (ct (v + 2 * h) + q) ≤ H ^ 2 * (1 + q ^ 2) := by
            simpa [show v + 2 * h - (u + 2 * h) = v - u by ring, ← hq_def] using
              hct_cot (u + 2 * h) (v + 2 * h) (by linarith) (by linarith)
          have hsum : Ccot * h * (-ct (u + 2 * h) - ct (v + 2 * h)) ≤ 2 * Ccot * M * h := by
            have hs : -ct (u + 2 * h) - ct (v + 2 * h) ≤ 2 * M := by
              linarith [(abs_le.mp (hct_bdd (u + 2 * h))).1, (abs_le.mp (hct_bdd (v + 2 * h))).1]
            exact (mul_le_mul_of_nonneg_left hs (mul_pos hCcot_pos hh0).le).trans_eq (by ring)
          have hrem : 0 ≤ (2 * Ccot * M * h + Ccot ^ 2 * h ^ 2) * q ^ 2 :=
            mul_nonneg (by positivity) (sq_nonneg q)
          linarith
        · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans
            (mul_nonneg (by positivity) (by positivity))
    have hch_le := circle_cotangent_smooth hHh_pos hch_per hchd hch'c hch_strict hch_cot
    have hchc : Continuous ch := continuous_iff_continuousAt.mpr fun u => (hchd u).continuousAt
    have hshift_int : ∫ u in (0 : ℝ)..π, ct (u + 2 * h) = ∫ u in (0 : ℝ)..π, ct u := by
      rw [intervalIntegral.integral_comp_add_right ct (2 * h), zero_add, add_comm π (2 * h)]
      exact periodic_pi_integral hct_per (fun a b =>
        IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
          hct_meas.aestronglyMeasurable (Eventually.of_forall hct_bdd)) (2 * h)
    have hct_sh_i : IntervalIntegrable (fun u => ct (u + 2 * h)) volume 0 π :=
      IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
        (hct_meas.comp (measurable_id.add_const (2 * h))).aestronglyMeasurable
        (Eventually.of_forall fun u => hct_bdd (u + 2 * h))
    have hlo_int := intervalIntegral.integral_mono_on Real.pi_pos.le
      (hct_sh_i.sub intervalIntegrable_const) (hchc.intervalIntegrable 0 π) fun u _ => hch_lower u
    rw [intervalIntegral.integral_sub hct_sh_i intervalIntegrable_const, hshift_int,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlo_int
    exact (by linarith : (∫ u in (0 : ℝ)..π, ct u) - π * Ccot * h ≤ ∫ u in (0 : ℝ)..π, ch u).trans
      hch_le
  clear hft_int hcot_lip; have hct_le : ∫ u in (0 : ℝ)..π, ct u ≤ π * H := by
    let hn : ℕ → ℝ := fun n => ((n : ℝ) + 3)⁻¹
    have hnt : Tendsto hn atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hl : Tendsto (fun n => (∫ u in (0 : ℝ)..π, ct u) - π * Ccot * hn n) atTop
        (𝓝 (∫ u in (0 : ℝ)..π, ct u)) := by
      simpa using tendsto_const_nhds.sub (hnt.const_mul (π * Ccot))
    have hr : Tendsto (fun n => π * √(H ^ 2 + 2 * Ccot * M * hn n + Ccot ^ 2 * hn n ^ 2))
        atTop (𝓝 (π * H)) := by
      have h1 : Tendsto (fun n => H ^ 2 + 2 * Ccot * M * hn n + Ccot ^ 2 * hn n ^ 2)
          atTop (𝓝 (H ^ 2)) := by
        simpa using (tendsto_const_nhds.add (hnt.const_mul (2 * Ccot * M))).add
          ((hnt.pow 2).const_mul (Ccot ^ 2))
      simpa [Real.sqrt_sq hH.le] using h1.sqrt.const_mul π
    refine le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun n => ?_)
    refine hbound_h (hn n) (by dsimp [hn]; positivity) ?_
    dsimp [hn]; rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨ct, hct_ge, hct_bdd, hct_per, hct_meas, hct_le⟩

lemma circle_cotangent_majorant {c : ℝ → ℝ} {H M : ℝ}
    (hH : 0 < H) (hM : 0 < M) (hper : ∀ u, c (u + π) = c u) (hbdd : ∀ u, |c u| ≤ M)
    (hcot : ∀ u v, 0 < v - u → v - u < π →
      let q := Real.cos (v - u) / Real.sin (v - u)
      (c u - q) * (c v + q) ≤ H ^ 2 * (1 + q ^ 2)) :
    ∃ ct : ℝ → ℝ, (∀ u, c u ≤ ct u) ∧ (∀ u, |ct u| ≤ M) ∧ (∀ u, ct (u + π) = ct u) ∧
      Measurable ct ∧ ∫ u in (0 : ℝ)..π, ct u ≤ π * H := by
  let δ : ℝ := arccot M
  have hδ_pos : 0 < δ := arccot_pos M
  have hδ_half : δ < π / 2 := by dsimp [δ, arccot]; linarith [Real.arctan_pos.mpr hM]
  have harccot_neg : arccot (-M) = π - δ := by dsimp [δ, arccot]; rw [Real.arctan_neg]; ring
  let f : ℝ → ℝ := fun u => u + arccot (c u)
  have hf_per : ∀ u, f (u + π) = f u + π := fun u => by dsimp [f]; rw [hper u]; ring
  have hf_lo : ∀ u, u + δ ≤ f u := fun u => by
    dsimp [f]; linarith [arccot_strictAnti.antitone (abs_le.mp (hbdd u)).2]
  have hf_hi : ∀ u, f u ≤ u + π - δ := fun u => by
    have := arccot_strictAnti.antitone (abs_le.mp (hbdd u)).1
    rw [harccot_neg] at this; dsimp [f]; linarith
  let ft : ℝ → ℝ := fun u => sInf (f '' Ici u)
  have hft_bdd : ∀ u, BddBelow (f '' Ici u) := fun u =>
    ⟨u + δ, by
      rintro _ ⟨w, hw, rfl⟩
      have hw' : u ≤ w := hw; linarith [hf_lo w]⟩
  have hft_ne : ∀ u, (f '' Ici u).Nonempty := fun u => ⟨f u, u, self_mem_Ici, rfl⟩
  have hft_mono : Monotone ft := fun u1 u2 h12 =>
    csInf_le_csInf (hft_bdd u1) (hft_ne u2) (image_mono (Ici_subset_Ici.mpr h12))
  have hft_lo : ∀ u, u + δ ≤ ft u := fun u =>
    le_csInf (hft_ne u) (by rintro _ ⟨w, hw, rfl⟩; linarith [hf_lo w, show u ≤ w from hw])
  have hft_le_f : ∀ u, ft u ≤ f u := fun u => csInf_le (hft_bdd u) ⟨u, self_mem_Ici, rfl⟩
  have hft_hi : ∀ u, ft u ≤ u + π - δ := fun u => (hft_le_f u).trans (hf_hi u)
  have hft_per : ∀ u, ft (u + π) = ft u + π := by
    intro u
    have himg : f '' Ici (u + π) = (fun y => y + π) '' (f '' Ici u) := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨f (w - π), ⟨w - π, by change u ≤ w - π; linarith [show u + π ≤ w from hw], rfl⟩,
          by have := hf_per (w - π); rw [sub_add_cancel] at this; exact this.symm⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w + π, by change u + π ≤ w + π; linarith [show u ≤ w from hw], hf_per w⟩
    dsimp [ft]; rw [himg]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (le_csInf ((hft_ne u).image _) ?_)
    · obtain ⟨y, hy, hlt⟩ := exists_lt_of_csInf_lt (hft_ne u) (lt_add_of_pos_right _ hε)
      have hle : sInf ((fun z => z + π) '' (f '' Ici u)) ≤ y + π :=
        csInf_le ⟨u + δ + π, by rintro _ ⟨z, hz, rfl⟩; linarith [csInf_le (hft_bdd u) hz, hft_lo u]⟩
          ⟨y, hy, rfl⟩
      linarith
    · rintro _ ⟨y, hy, rfl⟩; linarith [csInf_le (hft_bdd u) hy]
  let ct : ℝ → ℝ := fun u => Real.cos (ft u - u) / Real.sin (ft u - u)
  have hft_Ioo : ∀ u, ft u - u ∈ Ioo 0 π := fun u =>
    ⟨by linarith [hft_lo u], by linarith [hft_hi u]⟩
  have hct_ge : ∀ u, c u ≤ ct u := fun u => by
    rw [← cot_arccot (c u)]
    exact cot_strictAntiOn.antitoneOn (hft_Ioo u) ⟨arccot_pos _, arccot_lt_pi _⟩
      (by linarith [hft_le_f u])
  clear hf_per hft_le_f; have hct_bdd : ∀ u, |ct u| ≤ M := fun u => abs_le.mpr
    ⟨by
      have := cot_strictAntiOn.antitoneOn (hft_Ioo u) ⟨by linarith, by linarith⟩
        (show ft u - u ≤ π - δ by linarith [hft_hi u])
      rwa [← harccot_neg, cot_arccot] at this,
     by
      have := cot_strictAntiOn.antitoneOn ⟨hδ_pos, by linarith⟩ (hft_Ioo u)
        (show δ ≤ ft u - u by linarith [hft_lo u])
      rwa [cot_arccot] at this⟩
  have hct_per : ∀ u, ct (u + π) = ct u := fun u => by
    dsimp [ct]; rw [hft_per u, show ft u + π - (u + π) = ft u - u by ring]
  have hct_meas : Measurable ct := by
    have hm : Measurable fun u => ft u - u := hft_mono.measurable.sub measurable_id
    exact (Real.continuous_cos.measurable.comp hm).div (Real.continuous_sin.measurable.comp hm)
  have hct_cot : ∀ u v, 0 < v - u → v - u < π →
      let q := Real.cos (v - u) / Real.sin (v - u)
      (ct u - q) * (ct v + q) ≤ H ^ 2 * (1 + q ^ 2) := by
    intro u v huv0 huvπ q
    have hq_def : q = Real.cos (v - u) / Real.sin (v - u) := rfl
    by_cases h1 : q < ct u
    · by_cases h2 : -q < ct v
      · have hftu_lt : ft u < v := by
          by_contra h; have hge := not_lt.mp h
          linarith [cot_strictAntiOn.antitoneOn ⟨huv0, huvπ⟩ (hft_Ioo u) (by linarith)]
        have hftv_lt : ft v < u + π := by
          have hmq : -q = Real.cos (π - (v - u)) / Real.sin (π - (v - u)) := by
            rw [Real.cos_pi_sub, Real.sin_pi_sub, hq_def, neg_div]
          by_contra h; have hge := not_lt.mp h
          have := cot_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩ (hft_Ioo v)
            (show π - (v - u) ≤ ft v - v by linarith)
          rw [← hmq] at this; linarith
        have hsin_form : ∀ (x y : ℝ), x < y → y < x + π →
            (c x - Real.cos (y - x) / Real.sin (y - x)) *
              (c y + Real.cos (y - x) / Real.sin (y - x)) ≤
              H ^ 2 * (1 + (Real.cos (y - x) / Real.sin (y - x)) ^ 2) →
            Real.sin (y - f x) * Real.sin (f y - x) ≤
              H ^ 2 * Real.sin (f x - x) * Real.sin (f y - y) := by
          intro x y hxy hyx hin
          have hs0 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < y - x) (by linarith)
          have hsx : 0 < Real.sin (f x - x) := by
            simpa [f] using Real.sin_pos_of_pos_of_lt_pi (arccot_pos _) (arccot_lt_pi _)
          have hsy : 0 < Real.sin (f y - y) := by
            simpa [f] using Real.sin_pos_of_pos_of_lt_pi (arccot_pos _) (arccot_lt_pi _)
          have hcx : c x = Real.cos (f x - x) / Real.sin (f x - x) := by
            simpa [f] using (cot_arccot (c x)).symm
          have hcy : c y = Real.cos (f y - y) / Real.sin (f y - y) := by
            simpa [f] using (cot_arccot (c y)).symm
          rw [hcx, hcy, cot_sub_cot hsx.ne' hs0.ne', cot_add_cot hsy.ne' hs0.ne',
            one_add_cot_sq hs0.ne', show y - x - (f x - x) = y - f x by ring,
            show f y - y + (y - x) = f y - x by ring] at hin
          have hmul := mul_le_mul_of_nonneg_right hin
            (show 0 ≤ Real.sin (y - x) ^ 2 * Real.sin (f x - x) * Real.sin (f y - y) by positivity)
          have := hs0.ne'; have := hsx.ne'; have := hsy.ne'
          have hl : Real.sin (y - f x) / (Real.sin (f x - x) * Real.sin (y - x)) *
              (Real.sin (f y - x) / (Real.sin (f y - y) * Real.sin (y - x))) *
              (Real.sin (y - x) ^ 2 * Real.sin (f x - x) * Real.sin (f y - y)) =
              Real.sin (y - f x) * Real.sin (f y - x) := by field_simp
          have hr : H ^ 2 * (Real.sin (y - x) ^ 2)⁻¹ *
              (Real.sin (y - x) ^ 2 * Real.sin (f x - x) * Real.sin (f y - y)) =
              H ^ 2 * Real.sin (f x - x) * Real.sin (f y - y) := by field_simp
          rwa [hl, hr] at hmul
        have hsin_approx : ∀ ε > 0, ∃ a b : ℝ,
            ft u ≤ a ∧ a ≤ ft u + ε ∧ ft v ≤ b ∧ b ≤ ft v + ε ∧
            Real.sin (v - a) * Real.sin (b - u) ≤
              H ^ 2 * Real.sin (a - u) * Real.sin (b - v) := by
          intro ε hε
          obtain ⟨_, ⟨u', hu', rfl⟩, hu'lt⟩ := exists_lt_of_csInf_lt (hft_ne u)
            (lt_min hftu_lt (lt_add_of_pos_right _ hε))
          obtain ⟨_, ⟨v', hv', rfl⟩, hv'lt⟩ := exists_lt_of_csInf_lt (hft_ne v)
            (lt_min hftv_lt (lt_add_of_pos_right _ hε))
          have hu'ge : u ≤ u' := hu'; have hv'ge : v ≤ v' := hv'
          have hfu'v : f u' < v := lt_of_lt_of_le hu'lt (min_le_left _ _)
          have hfv'u : f v' < u + π := lt_of_lt_of_le hv'lt (min_le_left _ _)
          have hfu'gt : u' < f u' := by linarith [hf_lo u']
          have hfv'gt : v' < f v' := by linarith [hf_lo v']
          have hbase := hsin_form u' v' (by linarith) (by linarith)
            (hcot u' v' (by linarith) (by linarith))
          have htrig1 : Real.sin (f v' - u) * Real.sin (f u' - u') ≤
              Real.sin (f v' - u') * Real.sin (f u' - u) := by
            have hid : Real.sin (f v' - u') * Real.sin (f u' - u) -
                Real.sin (f v' - u) * Real.sin (f u' - u') =
                Real.sin (u' - u) * Real.sin (f v' - f u') := by
              have e1 : Real.sin (f v' - u') = Real.sin ((f v' - u) - (u' - u)) := by
                congr 1; ring
              have e2 : Real.sin (f u' - u') = Real.sin ((f u' - u) - (u' - u)) := by
                congr 1; ring
              have e3 : Real.sin (f v' - f u') = Real.sin ((f v' - u) - (f u' - u)) := by
                congr 1; ring
              rw [e1, e2, e3, Real.sin_sub (f v' - u), Real.sin_sub (f u' - u),
                Real.sin_sub (f v' - u)]; ring
            linarith [mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩ :
                0 ≤ Real.sin (u' - u))
              (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩ :
                0 ≤ Real.sin (f v' - f u'))]
          have htrig2 : Real.sin (v - f u') * Real.sin (f v' - v') ≤
              Real.sin (v' - f u') * Real.sin (f v' - v) := by
            have hid : Real.sin (v' - f u') * Real.sin (f v' - v) -
                Real.sin (v - f u') * Real.sin (f v' - v') =
                Real.sin (v' - v) * Real.sin (f v' - f u') := by
              have e1 : Real.sin (v' - f u') = Real.sin ((v - f u') + (v' - v)) := by
                congr 1; ring
              have e2 : Real.sin (f v' - v') = Real.sin ((f v' - v) - (v' - v)) := by
                congr 1; ring
              have e3 : Real.sin (f v' - f u') = Real.sin ((v - f u') + (f v' - v)) := by
                congr 1; ring
              rw [e1, e2, e3, Real.sin_add (v - f u'), Real.sin_sub (f v' - v),
                Real.sin_add (v - f u')]; ring
            linarith [mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩ :
                0 ≤ Real.sin (v' - v))
              (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩ :
                0 ≤ Real.sin (f v' - f u'))]
          have s1 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < f u' - u')
            (by linarith [hf_hi u'])
          have s2 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < f v' - v')
            (by linarith [hf_hi v'])
          have s3 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < f u' - u) (by linarith)
          have s4 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < f v' - v) (by linarith)
          have s5 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < v - f u') (by linarith)
          have s6 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < f v' - u') (by linarith)
          have hprod := mul_le_mul htrig1 htrig2 (by positivity) (by positivity)
          refine ⟨f u', f v', csInf_le (hft_bdd u) ⟨u', hu', rfl⟩,
            hu'lt.le.trans (min_le_right _ _), csInf_le (hft_bdd v) ⟨v', hv', rfl⟩,
            hv'lt.le.trans (min_le_right _ _), ?_⟩
          refine le_of_mul_le_mul_right ?_ (mul_pos s1 s2)
          calc Real.sin (v - f u') * Real.sin (f v' - u) *
                (Real.sin (f u' - u') * Real.sin (f v' - v'))
              = (Real.sin (f v' - u) * Real.sin (f u' - u')) *
                (Real.sin (v - f u') * Real.sin (f v' - v')) := by ring
            _ ≤ (Real.sin (f v' - u') * Real.sin (f u' - u)) *
                (Real.sin (v' - f u') * Real.sin (f v' - v)) := hprod
            _ = Real.sin (v' - f u') * Real.sin (f v' - u') *
                (Real.sin (f u' - u) * Real.sin (f v' - v)) := by ring
            _ ≤ H ^ 2 * Real.sin (f u' - u') * Real.sin (f v' - v') *
                (Real.sin (f u' - u) * Real.sin (f v' - v)) :=
                mul_le_mul_of_nonneg_right hbase (by positivity)
            _ = (H ^ 2 * Real.sin (f u' - u) * Real.sin (f v' - v)) *
                (Real.sin (f u' - u') * Real.sin (f v' - v')) := by ring
        have hsin_ft : Real.sin (v - ft u) * Real.sin (ft v - u) ≤
            H ^ 2 * Real.sin (ft u - u) * Real.sin (ft v - v) := by
          choose an bn han1 han2 hbn1 hbn2 hnab using
            fun n : ℕ => hsin_approx (((n : ℝ) + 1)⁻¹) (by positivity)
          have hinv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have han_t : Tendsto an atTop (𝓝 (ft u)) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa using hinv0.const_add (ft u)) han1 han2
          have hbn_t : Tendsto bn atTop (𝓝 (ft v)) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa using hinv0.const_add (ft v)) hbn1 hbn2
          exact le_of_tendsto_of_tendsto
            (((Real.continuous_sin.tendsto _).comp (han_t.const_sub v)).mul
              ((Real.continuous_sin.tendsto _).comp (hbn_t.sub_const u)))
            ((tendsto_const_nhds.mul
              ((Real.continuous_sin.tendsto _).comp (han_t.sub_const u))).mul
              ((Real.continuous_sin.tendsto _).comp (hbn_t.sub_const v)))
            (Eventually.of_forall hnab)
        have hs0 := Real.sin_pos_of_pos_of_lt_pi huv0 huvπ
        have hsu := Real.sin_pos_of_pos_of_lt_pi (hft_Ioo u).1 (hft_Ioo u).2
        have hsv := Real.sin_pos_of_pos_of_lt_pi (hft_Ioo v).1 (hft_Ioo v).2
        dsimp [ct]; rw [hq_def, cot_sub_cot hsu.ne' hs0.ne', cot_add_cot hsv.ne' hs0.ne',
          one_add_cot_sq hs0.ne', show v - u - (ft u - u) = v - ft u by ring,
          show ft v - v + (v - u) = ft v - u by ring]
        have hdiv := div_le_div_of_nonneg_right hsin_ft
          (show 0 ≤ Real.sin (ft u - u) * Real.sin (ft v - v) * Real.sin (v - u) ^ 2 by positivity)
        have := hs0.ne'; have := hsu.ne'; have := hsv.ne'
        have hl : Real.sin (v - ft u) * Real.sin (ft v - u) /
            (Real.sin (ft u - u) * Real.sin (ft v - v) * Real.sin (v - u) ^ 2) =
            Real.sin (v - ft u) / (Real.sin (ft u - u) * Real.sin (v - u)) *
              (Real.sin (ft v - u) / (Real.sin (ft v - v) * Real.sin (v - u))) := by field_simp
        have hr : H ^ 2 * Real.sin (ft u - u) * Real.sin (ft v - v) /
            (Real.sin (ft u - u) * Real.sin (ft v - v) * Real.sin (v - u) ^ 2) =
            H ^ 2 * (Real.sin (v - u) ^ 2)⁻¹ := by field_simp
        rwa [hl, hr] at hdiv
      · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans (by positivity)
    · by_cases h2 : ct v ≤ -q
      · have hcu := hct_ge u; have hcv := hct_ge v
        exact (show (ct u - q) * (ct v + q) ≤ (c u - q) * (c v + q) by nlinarith).trans
          (hcot u v huv0 huvπ)
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans (by positivity)
  clear hf_lo; exact circle_cotangent_steklov hH hM hδ_pos hδ_half hft_mono hft_lo hft_hi hft_per
    hct_ge hct_bdd hct_per hct_meas hct_cot

/-- Sharp circle-cotangent inequality: any bounded `π`-periodic integrable function `c : ℝ → ℝ`
satisfying `(c u - cot(v - u))(c v + cot(v - u)) ≤ H² (1 + cot²(v - u))` for all `0 < v - u < π`
has `∫₀^π c(u) du ≤ π H` (with equality for `c ≡ H`). -/
theorem circle_cotangent_ineq {c : ℝ → ℝ} {H M : ℝ}
    (hH : 0 ≤ H) (hM : 0 < M) (hper : ∀ u, c (u + π) = c u) (hbdd : ∀ u, |c u| ≤ M)
    (hint : IntervalIntegrable c volume 0 π)
    (hcot : ∀ u v, 0 < v - u → v - u < π →
      let q := Real.cos (v - u) / Real.sin (v - u)
      (c u - q) * (c v + q) ≤ H ^ 2 * (1 + q ^ 2)) :
    ∫ u in (0 : ℝ)..π, c u ≤ π * H := by
  have hpos : ∀ H' : ℝ, H < H' → ∫ u in (0 : ℝ)..π, c u ≤ π * H' := by
    intro H' hH'
    obtain ⟨ct, hge, hct_b, -, hct_m, hct_le⟩ :=
      circle_cotangent_majorant (lt_of_le_of_lt hH hH') hM hper hbdd fun u v h1 h2 =>
        (hcot u v h1 h2).trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
    have hct_i : IntervalIntegrable ct volume 0 π :=
      IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
        hct_m.aestronglyMeasurable (Eventually.of_forall hct_b)
    exact (intervalIntegral.integral_mono_on Real.pi_pos.le hint hct_i fun u _ =>
      hge u).trans hct_le
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht : Tendsto (fun n : ℕ => π * (H + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (π * H)) := by
    simpa using (h0.const_add H).const_mul π
  exact ge_of_tendsto ht (Eventually.of_forall fun n =>
    hpos (H + ((n : ℝ) + 1)⁻¹) (lt_add_of_pos_right H (by positivity)))

end Mathoverflow160754

end
