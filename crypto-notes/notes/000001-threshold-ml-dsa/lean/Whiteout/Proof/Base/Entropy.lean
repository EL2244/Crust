import Whiteout.Proof.Base.Types
import Whiteout.Hints.Calls
/-! # Entropy of a commitment for a good matrix -/

open MeasureTheory
open scoped ENNReal BigOperators Classical
set_option linter.unusedSectionVars false
namespace Whiteout.Base.Good
open AdaptiveHints.Proof
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [AddCommGroup G] [Fintype G]

lemma ghat_anti {s s' : ι → ℝ} (h0 : ∀ i, 0 < s' i) (h : ∀ i, s' i ≤ s i) (ξ : ι → ℝ) :
    ghat s ξ ≤ ghat s' ξ := by
  unfold ghat
  refine Real.exp_le_exp.2 ?_
  have : ∑ i, s' i ^ 2 * ξ i ^ 2 ≤ ∑ i, s i ^ 2 * ξ i ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (h0 i).le (h i) 2) (sq_nonneg _)
  have hπ : 0 ≤ 2 * Real.pi ^ 2 := by positivity
  nlinarith

lemma eps_anti (Abar : (ι → ℤ) →+ G) {s s' : ι → ℝ} (h0 : ∀ i, 0 < s' i) (h : ∀ i, s' i ≤ s i) :
    eps Abar s ≤ eps Abar s' :=
  ENNReal.tsum_le_tsum fun ξ => ENNReal.ofReal_le_ofReal (ghat_anti h0 h ξ)
noncomputable def Zc (s u : ι → ℝ) : ℝ := ∏ i, theta (s i) (u i) / (s i * √(2 * Real.pi))

lemma Zc_pos {s : ι → ℝ} (hs : ∀ i, 0 < s i) (u : ι → ℝ) : 0 < Zc s u :=
  Finset.prod_pos fun i _ => div_pos (theta_pos (hs i) _) (by have := hs i; positivity)

lemma phi_eq {s : ι → ℝ} (hs : ∀ i, 0 < s i) (u : ι → ℝ) (z : ι → ℤ) :
    phi s (fun i => z i - u i) = Zc s u * ∏ i, dpm (s i) (u i) (z i) := by
  unfold phi Zc
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := (theta_pos (hs i) (u i)).ne'
  unfold phi1 dpm
  field_simp

lemma coset_mass (Abar : (ι → ℤ) →+ G) {s : ι → ℝ} (hs : ∀ i, 0 < s i) (u : ι → ℝ) (om : G) :
    D s u {z | Abar z = om} = ENNReal.ofReal (cosetSum Abar s u om / Zc s u) := by
  have hZ := Zc_pos hs u
  rw [← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet, cosetSum,
    ← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg]
  · refine tsum_congr fun z => ?_
    by_cases hz : Abar z = om
    · rw [Set.indicator_of_mem (by exact hz), if_pos hz, D_singleton, phi_eq hs,
        mul_div_cancel_left₀ _ hZ.ne']
    · rw [Set.indicator_of_notMem (by exact hz), if_neg hz]; simp
  · intro z
    refine div_nonneg ?_ hZ.le
    split_ifs
    exacts [(phi_pos hs _).le, le_rfl]
  · exact (summable_coset Abar hs u om).div_const _

lemma sum_coset (Abar : (ι → ℤ) →+ G) {s : ι → ℝ} (hs : ∀ i, 0 < s i) (u : ι → ℝ) :
    ∑ om, cosetSum Abar s u om = Zc s u := by
  have := isProbabilityMeasure_D hs u
  have hZ := Zc_pos hs u
  have hn : ∀ om, 0 ≤ cosetSum Abar s u om / Zc s u := fun om =>
    div_nonneg (tsum_nonneg fun z => by split_ifs; exacts [(phi_pos hs _).le, le_rfl]) hZ.le
  have h1 : ∑ om : G, D s u {z | Abar z = om} = 1 := by
    rw [← measure_biUnion_finset (s := Finset.univ) (f := fun om : G => {z | Abar z = om})]
    · have : (⋃ om ∈ (Finset.univ : Finset G), {z : ι → ℤ | Abar z = om}) = Set.univ := by
        ext z; simp
      rw [this, measure_univ]
    · intro a _ b _ hab
      exact Set.disjoint_left.2 fun z ha hb => hab (ha.symm.trans hb)
    · intro a _; exact (Set.to_countable _).measurableSet
  simp only [coset_mass Abar hs u] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg fun om _ => hn om, ENNReal.ofReal_eq_one, ← Finset.sum_div,
    div_eq_one_iff_eq hZ.ne'] at h1
  exact h1

theorem point_mass {Abar : (ι → ℤ) →+ G} {T : Type} {s' : T → ι → ℝ} {ε : ℝ} (hL : SmoothAt Abar s' ε)
    {sb : ι → ℝ} (t : T) (hsb : ∀ i, s' t i ≤ sb i) (u : ι → ℝ) (om : G) :
    D sb u {z | Abar z = om} ≤ ENNReal.ofReal ((1 + ε) / (1 - ε)) / Fintype.card G := by
  have hs : ∀ i, 0 < sb i := fun i => (hL.pos t i).trans_le (hsb i)
  have hε := (eps_anti Abar (hL.pos t) hsb).trans (hL.eps_le t)
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1 : 0 < 1 - ε := by linarith [hL.lt_one]
  have hlo : 1 - ε ≤ Zc sb u := by
    rw [← sum_coset Abar hs u]
    calc 1 - ε = ∑ _om : G, (1 - ε) / Fintype.card G := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
      _ ≤ _ := Finset.sum_le_sum fun om _ => (cosetSum_mem hL.onto hs hL.nonneg hε u om).1
  have hhi := (cosetSum_mem hL.onto hs hL.nonneg hε u om).2
  rw [coset_mass Abar hs, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hc]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ (1 + ε) / Fintype.card G := by have := hL.nonneg; positivity
  calc cosetSum Abar sb u om / Zc sb u ≤ ((1 + ε) / Fintype.card G) / (1 - ε) :=
        div_le_div₀ h0 hhi h1 hlo
    _ = _ := by field_simp

lemma pr_le_card {Z : Type} (p : PMF Z) (f : Z → G) {m : ℝ≥0∞}
    (hm : ∀ om, Pr p (fun r => f r = om) ≤ m) (E : G → Prop) {N : ℕ}
    (hN' : {om | E om}.ncard ≤ N) : Pr p (fun r => E (f r)) ≤ N * m := by
  have hN : (Finset.univ.filter E).card ≤ N := by
    rw [← Set.ncard_coe_finset]; simpa using hN'
  unfold Pr at *
  have : {r | E (f r)} = ⋃ om ∈ Finset.univ.filter E, {r | f r = om} := by
    ext r; simp
  rw [this]
  calc _ ≤ ∑ om ∈ Finset.univ.filter E, p.toOuterMeasure {r | f r = om} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _om ∈ Finset.univ.filter E, m := Finset.sum_le_sum fun om _ => hm om
    _ ≤ N * m := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr

end

lemma bound_pow {ε : ℝ} (h0 : 0 ≤ ε) (h : ε ≤ 1 / 2) {N k c : ℕ} (hN : 3 * N * 2 ^ k ≤ c) (hc : 0 < c) :
    (N : ℝ≥0∞) * (ENNReal.ofReal ((1 + ε) / (1 - ε)) / c) ≤ 2⁻¹ ^ k := by
  have h3 : ENNReal.ofReal ((1 + ε) / (1 - ε)) ≤ 3 := by
    have : (1 + ε) / (1 - ε) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    simpa using ENNReal.ofReal_le_ofReal this
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hN' : (3 * N * 2 ^ k : ℝ≥0∞) ≤ c := by exact_mod_cast hN
  calc _ ≤ (N : ℝ≥0∞) * (3 / c) := by gcongr
    _ = (3 * N) / c := by rw [mul_div_assoc', mul_comm]
    _ ≤ 2⁻¹ ^ k := by
      rw [ENNReal.div_le_iff hc0 (ENNReal.natCast_ne_top c), ← ENNReal.inv_pow]
      calc (3 * N : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ k)⁻¹ * (3 * N * 2 ^ k) := by
            rw [mul_comm ((2 : ℝ≥0∞) ^ k)⁻¹, mul_assoc (3 * (N : ℝ≥0∞)),
              ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
        _ ≤ _ := by gcongr

end Whiteout.Base.Good
