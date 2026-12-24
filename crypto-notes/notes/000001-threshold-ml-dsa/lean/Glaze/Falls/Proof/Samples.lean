import Glaze.Falls.Statement.Samples

/-! # Each own secret rounds the samples to one list -/

noncomputable section

namespace Glaze.Falls.Samples

open Finset
open scoped ENNReal

theorem Rounds.unique {Entry : Type} [Fintype Entry] {p ce : ℕ} (hp : 0 < p) {cm : ℤ} {va os : Entry → ℤ} {w w' : ZMod p}
    (h : Rounds p ce cm va os w) (h' : Rounds p ce cm va os w') : w = w' := by
  obtain ⟨x, l, u, e⟩ := h
  obtain ⟨x', l', u', e'⟩ := h'
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨z, hz⟩ := (e.symm.trans e').dvd
  have c0 : (0 : ℤ) < ce := by omega
  have hx : x' - x = ce * (p * z - w'.val + w.val) := by linear_combination hz
  have e0 : p * z - w'.val + w.val = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with m | m <;> nlinarith
  have : ((w.val : ℤ) : ZMod p) = (w'.val : ℤ) := by
    rw [show (w'.val : ℤ) = w.val + p * z by linarith]
    simp
  simpa using this

theorem claim : Claim := by
  intro State Place Entry Directions _ p ce cm va shown sampler before fall μ bad hp inj hμ
  rw [PMF.toOuterMeasure_bind_apply]
  refine (ENNReal.tsum_le_tsum (g := fun σ => before σ * (sampler.card * μ) + bad.indicator before σ) fun σ => ?_).trans
    (by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.toOuterMeasure_apply])
  by_cases hσ : σ ∈ bad
  · rw [Set.indicator_of_mem hσ]
    refine le_add_left (mul_le_of_le_one_right' ?_)
    exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))
  refine le_add_right (mul_le_mul_right ?_ _)
  let D : (Entry → ℤ) → Set Directions := fun os => {d | ∀ i, Rounds (p i) (ce i) (cm σ i) (va σ i) os (shown σ d i)}
  have one : ∀ os, ((fall σ).map Prod.fst).toOuterMeasure (D os) ≤ μ := fun os => by
    rcases (D os).eq_empty_or_nonempty with e | ⟨d, hd⟩
    · simp [e]
    · rw [show D os = {d} from Set.eq_singleton_iff_unique_mem.2
        ⟨hd, fun d' hd' => inj σ (funext fun i => (hd' i).unique (hp i) (hd i))⟩, PMF.toOuterMeasure_apply_singleton]
      exact hμ σ hσ d
  calc _ ≤ ((fall σ).map Prod.fst).toOuterMeasure (⋃ os ∈ sampler, D os) := by
        rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
        exact MeasureTheory.measure_mono fun x hx => Set.mem_biUnion hx.1 hx.2
    _ ≤ ∑ os ∈ sampler, ((fall σ).map Prod.fst).toOuterMeasure (D os) := MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ _ := (sum_le_card_nsmul _ _ μ fun os _ => one os).trans_eq (nsmul_eq_mul _ _)

theorem small {size a n : ℕ} {μ : ℝ≥0∞} (h : a * 2 ^ 128 ≤ 2 ^ n) (hs : size ≤ a) (hμ : μ ≤ (2 ^ n)⁻¹) : size * μ ≤ (2 ^ 128)⁻¹ := by
  have h' : (size : ℝ≥0∞) * 2 ^ 128 ≤ 2 ^ n := by exact_mod_cast (Nat.mul_le_mul_right _ hs).trans h
  rw [ENNReal.le_inv_iff_mul_le, mul_right_comm]
  exact (mul_le_mul' h' hμ).trans_eq (ENNReal.mul_inv_cancel (by simp) (by simp))

theorem figures : Figures :=
  ⟨by decide +kernel, fun _ _ => ⟨small (by decide +kernel), small (by decide +kernel)⟩⟩

end Glaze.Falls.Samples

end
