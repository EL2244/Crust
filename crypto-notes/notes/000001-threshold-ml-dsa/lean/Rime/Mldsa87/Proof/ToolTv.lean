import Rime.Mldsa87.Proof.ToolTvSpec
noncomputable section
namespace Rime
open Common
open scoped ENNReal
variable {β γ : Type} (p q r : PMF β)

theorem min_add_tsub (a b : ℝ≥0∞) : min a b + (a - b) = a := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]
theorem common_add_tv : ∑' a, min (p a) (q a) + tv p q = 1 := by
  rw [tv, ← ENNReal.tsum_add, ← p.tsum_coe]; exact tsum_congr fun a => min_add_tsub _ _
theorem common_ne_top : ∑' a, min (p a) (q a) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans (common_add_tv p q).le)
theorem tv_le_one : tv p q ≤ 1 := le_add_self.trans (common_add_tv p q).le
theorem tv_self : tv p p = 0 := by simp [tv]
theorem tv_symm : tv p q = tv q p := by
  have h := common_add_tv q p
  simp only [min_comm (q _)] at h
  exact (ENNReal.add_right_inj (common_ne_top p q)).1 ((common_add_tv p q).trans h.symm)
theorem tv_triangle : tv p r ≤ tv p q + tv q r := by
  rw [tv, tv, tv, ← ENNReal.tsum_add]; exact ENNReal.tsum_le_tsum fun _ => tsub_le_tsub_add_tsub
theorem avg_le_tv (F : β → ℝ≥0∞) (h : ∀ a, F a ≤ 1) : avg p F ≤ avg q F + tv p q := by
  rw [avg, avg, tv, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => (mul_le_mul_left (le_add_tsub (a := p a) (b := q a)) _).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right' (h a))
theorem measure_eq_avg (S : Set β) : p.toOuterMeasure S = avg p (S.indicator 1) := by
  rw [PMF.toOuterMeasure_apply, avg]
  refine tsum_congr fun a => ?_
  by_cases h : a ∈ S <;> simp [h]
theorem tv_eq_iSup : tv p q = ⨆ S : Set β, p.toOuterMeasure S - q.toOuterMeasure S := by
  refine le_antisymm (le_iSup_of_le {a | q a ≤ p a} ?_) (iSup_le fun S => tsub_le_iff_left.2 ?_)
  · have fin : q.toOuterMeasure {a | q a ≤ p a} ≠ ⊤ := by
      rw [PMF.toOuterMeasure_apply]; exact q.tsum_coe_indicator_ne_top _
    refine ENNReal.le_sub_of_add_le_left fin (le_of_eq ?_)
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tv, ← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    by_cases h : q a ≤ p a
    · simp only [Set.indicator_of_mem (show a ∈ {a | q a ≤ p a} from h), add_tsub_cancel_of_le h]
    · simp only [Set.indicator_of_notMem (show a ∉ {a | q a ≤ p a} from h), tsub_eq_zero_of_le (not_le.1 h).le, add_zero]
  · rw [measure_eq_avg, measure_eq_avg]
    exact avg_le_tv p q _ fun a => by by_cases h : a ∈ S <;> simp [h]
theorem tv_bind (K K' : β → PMF γ) : tv (p.bind K) (q.bind K') ≤ tv p q + avg p fun a => tv (K a) (K' a) := by
  have one (a : β) (c : γ) : p a * K a c ≤ q a * K' a c + ((p a - q a) * K a c + p a * (K a c - K' a c)) := by
    calc p a * K a c = min (p a) (q a) * K a c + (p a - q a) * K a c := by rw [← add_mul, min_add_tsub]
      _ ≤ min (p a) (q a) * (K' a c + (K a c - K' a c)) + (p a - q a) * K a c := by gcongr; exact le_add_tsub
      _ ≤ q a * K' a c + p a * (K a c - K' a c) + (p a - q a) * K a c := by
          rw [mul_add]; gcongr; exacts [min_le_right _ _, min_le_left _ _]
      _ = _ := by ring
  calc tv (p.bind K) (q.bind K') ≤ ∑' c, ∑' a, ((p a - q a) * K a c + p a * (K a c - K' a c)) := by
        refine ENNReal.tsum_le_tsum fun c => tsub_le_iff_left.2 ?_
        rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
        exact ENNReal.tsum_le_tsum fun a => one a c
    _ = _ := by
        rw [ENNReal.tsum_comm, tv, avg, ← ENNReal.tsum_add]
        refine tsum_congr fun a => ?_
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, tv]
theorem tv_bind_le (K K' : β → PMF γ) {δ : ℝ≥0∞} (h : ∀ a, tv (K a) (K' a) ≤ δ) : tv (p.bind K) (q.bind K') ≤ tv p q + δ := by
  refine (tv_bind p q K K').trans (add_le_add le_rfl ((ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a) _).trans_eq ?_))
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem tv_bind_same (K : β → PMF γ) : tv (p.bind K) (q.bind K) ≤ tv p q :=
  (tv_bind_le p q K K fun _ => (tv_self _).le).trans_eq (add_zero _)
theorem tv_map (f : β → γ) : tv (p.map f) (q.map f) ≤ tv p q := tv_bind_same p q _
theorem tv_le_of_mul (c : ℝ≥0∞) (h : ∀ a, c * q a ≤ p a) : tv p q ≤ 1 - c := by
  have c1 : c ≤ 1 := by
    have := ENNReal.tsum_le_tsum h
    rwa [ENNReal.tsum_mul_left, PMF.tsum_coe, PMF.tsum_coe, mul_one] at this
  refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top c1) (le_trans ?_ (common_add_tv p q).le)
  refine add_le_add ?_ le_rfl
  calc c = ∑' a, c * q a := by rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    _ ≤ _ := ENNReal.tsum_le_tsum fun a => le_min (h a) (mul_le_of_le_one_left' c1)
theorem tv_each (n : ℕ) (P P' : Fin n → PMF β) : tv (each n P) (each n P') ≤ ∑ i, tv (P i) (P' i) := by
  induction n with
  | zero => exact (tv_self _).le.trans zero_le
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact tv_bind_le (P 0) (P' 0) _ _ fun a => (tv_bind_same _ _ _).trans (ih _ _)
theorem varies : Varies := ⟨fun _ _ p q r => ⟨tv_eq_iSup p q, tv_symm p q, tv_triangle p q r, avg_le_tv p q, tv_bind p q,
  tv_le_of_mul p q⟩, fun n _ => tv_each n⟩
end Rime
