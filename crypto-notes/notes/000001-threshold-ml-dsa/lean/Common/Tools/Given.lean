import Common.Tools.Ratio
/-! # Conditioning on a test

`given p test` draws from `p` until the value passes. If the test passes with probability `π`, conditioning costs the
factor `1/π`, or the distance `1 - π`. -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {β γ : Type} {p p' : PMF β} {test : β → Prop}

theorem event_ne_zero_iff {E : Set β} : p.toOuterMeasure E ≠ 0 ↔ ∃ x ∈ E, x ∈ p.support := by
  rw [ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
  exact ⟨fun ⟨x, a, b⟩ => ⟨x, b, a⟩, fun ⟨x, a, b⟩ => ⟨x, b, a⟩⟩
theorem given_of_null (h : p.toOuterMeasure {x | test x} = 0) : given p test = p :=
  dif_neg fun e => event_ne_zero_iff.2 e h
theorem given_apply (h : p.toOuterMeasure {x | test x} ≠ 0) (x : β) :
    given p test x = (if test x then p x else 0) * (p.toOuterMeasure {x | test x})⁻¹ := by
  rw [given, dif_pos (event_ne_zero_iff.1 h), PMF.filter_apply, PMF.toOuterMeasure_apply]
  simp [Set.indicator_apply]
theorem given_passes (h : p.toOuterMeasure {x | test x} ≠ 0) {x : β} (hx : x ∈ (given p test).support) : test x := by
  by_contra c
  exact hx (by simp [given_apply h, c])
theorem support_given_subset : (given p test).support ⊆ p.support := fun x hx z => by
  by_cases h : p.toOuterMeasure {x | test x} = 0
  · exact hx (by rwa [given_of_null h])
  · exact hx (by simp [given_apply h, show p x = 0 from z])
theorem ratioLe_given (p : PMF β) (test : β → Prop) : RatioLe (p.toOuterMeasure {x | test x})⁻¹ (given p test) p := by
  intro x
  by_cases h : p.toOuterMeasure {x | test x} = 0
  · rw [given_of_null h]; exact le_mul_of_one_le_left' (by simp [h])
  · rw [given_apply h, mul_comm]; exact mul_le_mul_right (by split <;> simp) _
theorem ratioLe_given_of_le {π : ℝ≥0∞} (h : π ≤ p.toOuterMeasure {x | test x}) : RatioLe π⁻¹ (given p test) p :=
  (ratioLe_given p test).mono (ENNReal.inv_le_inv.2 h)
/-- The mean over passing values, scaled back. -/
theorem mul_mean_given (p : PMF β) (test : β → Prop) (φ : β → ℝ≥0∞) :
    p.toOuterMeasure {x | test x} * mean (given p test) φ = mean p fun x => if test x then φ x else 0 := by
  by_cases h : p.toOuterMeasure {x | test x} = 0
  · rw [h, zero_mul]
    refine (nonpos_iff_eq_zero.1 (mean_le p fun x hx => ?_)).symm
    have : ¬ test x := fun c => event_ne_zero_iff.2 ⟨x, c, hx⟩ h
    simp [this]
  rw [mean, mean, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [given_apply h, ← mul_assoc, mul_comm (ite _ _ _), ← mul_assoc, ENNReal.mul_inv_cancel h (event_ne_top _ _), one_mul]
  split <;> simp
theorem excess_given (p : PMF β) (test : β → Prop) : excess (given p test) p ≤ p.toOuterMeasure {x | ¬ test x} := by
  have := (ratioLe_given p test).excess_le
  rw [inv_inv] at this
  exact this.trans (tsub_le_iff_left.2 (event_compl p {x | test x}).ge)
theorem statDist_given (p : PMF β) (test : β → Prop) :
    statDist (given p test) p ≤ (p.toOuterMeasure {x | ¬ test x}).toReal :=
  statDist_le_toReal (event_ne_top _ _) (excess_given p test)
theorem toReal_event_compl (p : PMF β) (E : Set β) : (p.toOuterMeasure Eᶜ).toReal = 1 - (p.toOuterMeasure E).toReal := by
  have := congrArg ENNReal.toReal (event_compl p E)
  rw [ENNReal.toReal_add (event_ne_top _ _) (event_ne_top _ _), ENNReal.toReal_one] at this
  linarith
theorem statDist_given_le (p : PMF β) (test : β → Prop) :
    statDist (given p test) p ≤ 1 - (p.toOuterMeasure {x | test x}).toReal :=
  toReal_event_compl p {x | test x} ▸ statDist_given p test
/-- A ratio bound passes to the conditioned distribution on the left, at the factor `1/π`. -/
theorem RatioLe.given_left {k π : ℝ≥0∞} (h : RatioLe k p p') (l : π ≤ p.toOuterMeasure {x | test x}) :
    RatioLe (π⁻¹ * k) (given p test) p' := (ratioLe_given_of_le l).trans h
/-- Ratio bounds both ways pass to both conditioned distributions. -/
theorem RatioLe.given {k k' : ℝ≥0∞} (h : RatioLe k p p') (h' : RatioLe k' p' p) (test : β → Prop) :
    RatioLe (k * k') (given p test) (given p' test) := by
  by_cases z : p.toOuterMeasure {x | test x} = 0
  · by_cases z' : p'.toOuterMeasure {x | test x} = 0
    · rw [given_of_null z, given_of_null z']; exact h.mono (le_mul_of_one_le_right' h'.one_le)
    · obtain ⟨x, a, b⟩ := event_ne_zero_iff.1 z'
      exact absurd z (event_ne_zero_iff.2 ⟨x, a, h'.support_subset b⟩)
  have z' : p'.toOuterMeasure {x | test x} ≠ 0 := by
    obtain ⟨x, a, b⟩ := event_ne_zero_iff.1 z
    exact event_ne_zero_iff.2 ⟨x, a, h.support_subset b⟩
  intro x
  rw [given_apply z, given_apply z', mul_mul_mul_comm]
  refine mul_le_mul' (by split <;> simp [h x]) ?_
  have := h'.event_le {x | test x}
  calc (p.toOuterMeasure {x | test x})⁻¹
      = (p.toOuterMeasure {x | test x})⁻¹ * (p'.toOuterMeasure {x | test x} * (p'.toOuterMeasure {x | test x})⁻¹) := by
        rw [ENNReal.mul_inv_cancel z' (event_ne_top _ _), mul_one]
    _ ≤ (p.toOuterMeasure {x | test x})⁻¹ * (k' * p.toOuterMeasure {x | test x} * (p'.toOuterMeasure {x | test x})⁻¹) := by
        gcongr
    _ = _ := by
        rw [mul_comm k', ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel z (event_ne_top _ _), one_mul]
/-- A draw splits into the verdict of the test and a draw given the verdict. -/
theorem bind_given (p : PMF β) (test : β → Prop) :
    (p.map test).bind (fun v => given p fun x => test x = v) = p := by
  refine PMF.ext fun x => ?_
  rw [← mean_ind_eq, mean_bind, ← mean_ind_eq p]
  have e (v : Prop) : p.map test v * mean (given p fun y => test y = v) (fun b => ind (b = x)) =
      mean p fun y => if test y = v then ind (y = x) else 0 := by
    have := mul_mean_given p (fun y => test y = v) (fun b => ind (b = x))
    convert this using 2
    · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
    · funext y; congr
  rw [mean, tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (test y) fun v hv => if_neg hv.symm, if_pos rfl]
/-- Conditioned distributions lie at most `1/π` times as far apart, in the direction of the larger pass rate. -/
theorem excess_given_given (l : p'.toOuterMeasure {x | test x} ≤ p.toOuterMeasure {x | test x})
    (z' : p'.toOuterMeasure {x | test x} ≠ 0) :
    excess (given p test) (given p' test) ≤ excess p p' * (p.toOuterMeasure {x | test x})⁻¹ := by
  have z : p.toOuterMeasure {x | test x} ≠ 0 := fun e => z' (nonpos_iff_eq_zero.1 (e ▸ l))
  rw [excess, excess, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun x => tsub_le_iff_left.2 ?_
  rw [given_apply z, given_apply z']
  split
  · calc _ ≤ (p' x + (p x - p' x)) * (p.toOuterMeasure {x | test x})⁻¹ := mul_le_mul_left le_add_tsub _
      _ ≤ _ := by rw [add_mul]; gcongr
  · simp
theorem statDist_given_given {π : ℝ} (h0 : 0 < π) (l : .ofReal π ≤ p.toOuterMeasure {x | test x})
    (l' : .ofReal π ≤ p'.toOuterMeasure {x | test x}) : statDist (given p test) (given p' test) ≤ statDist p p' / π := by
  have key (p p' : PMF β) (l : .ofReal π ≤ p.toOuterMeasure {x | test x}) (l' : .ofReal π ≤ p'.toOuterMeasure {x | test x})
      (c : p'.toOuterMeasure {x | test x} ≤ p.toOuterMeasure {x | test x}) :
      statDist (given p test) (given p' test) ≤ statDist p p' / π := by
    rw [statDist_le_iff (div_nonneg (statDist_nonneg _ _) h0.le), ENNReal.ofReal_div_of_pos h0, ofReal_statDist,
      div_eq_mul_inv]
    refine (excess_given_given c ((ENNReal.ofReal_pos.2 h0).trans_le l').ne').trans ?_
    gcongr
  rcases le_total (p'.toOuterMeasure {x | test x}) (p.toOuterMeasure {x | test x}) with c | c
  · exact key p p' l l' c
  · rw [statDist_comm, statDist_comm p]; exact key p' p l' l c
end Common
