import LowerBounds.Joint.Main

/-! # The premises on short pieces can be met

* `two_keys_meet`: two keys one deviation apart, pieces at zero, and a simulator that outputs nothing, with error equal to the
  pass rate.
* `stock_moments`: a coefficient uniform on `[-4, 4]` has the moments that `ClaimLongShift` asks for. -/

open Finset

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Witness

/-- Two signers, one coordinate, keys that shift by 0 or 1, and every attempt passes. -/
noncomputable def twoKeys : ShortRun (Fin 2) 1 Unit Bool Unit where
  data _ := 1
  data_prob := ⟨by simp, by simp⟩
  key _ _ := 1 / 2
  key_prob _ := ⟨fun _ => by norm_num, by simp⟩
  shift _ a _ := if a then 1 else 0
  piece _ _ := 0
  before _ _ _ := 1
  before_prob _ _ := ⟨by simp, by simp⟩
  pass _ _ _ := 1
  pass_nonneg _ _ _ := zero_le_one
  pass_le _ _ _ := le_rfl
  σ _ := 1
  σ_pos _ := one_pos

theorem two_keys_meet : twoKeys.rate = 1 ∧ twoKeys.Long 1 (1 / 2) ∧
    (∀ c a i, Tails (twoKeys.before c a) (twoKeys.piece · i) 0 fun v => 1 / 2 * twoKeys.proxy v) ∧
    (∀ c a, Tails (twoKeys.before c a) (fun ω => ∑ i, twoKeys.piece ω i) (∑ _i : Fin 2, 0) twoKeys.proxy) ∧
    ∀ S, twoKeys.err costH S (fun _ (_ : Unit) => 0) (fun _ _ => 0) = 1 ∧
      twoKeys.err costL S (fun _ (_ : Unit) => 0) (fun _ _ => 0) = 1 := by
  have pos : ∀ v : Fin 1 → ℝ, v ≠ 0 → 0 < twoKeys.proxy v := fun v h => by
    have : v 0 ≠ 0 := fun e => h (funext fun i => by rw [Subsingleton.elim i 0, e]; rfl)
    simp only [ShortRun.proxy, twoKeys, Fin.sum_univ_one, one_mul]; positivity
  refine ⟨by simp [ShortRun.rate, twoKeys], fun c a => ?_, fun c a i v h => ⟨by linarith [pos v h], fun r hr => ?_⟩,
    fun c a v h => ⟨pos v h, fun r hr => ?_⟩, fun S => ?_⟩
  · cases a <;> simp [pr, twoKeys] <;> norm_num
  · simp only [pr, twoKeys, sub_self, zero_dotProduct, abs_zero, not_lt.2 hr, if_false, sum_const_zero]; positivity
  · simp only [pr, twoKeys, sub_self, zero_dotProduct, abs_zero, not_lt.2 hr, if_false, sum_const_zero]; positivity
  · have one : ∀ (cost : ℝ → ℝ → ℝ), cost 0 0 = 0 → cost 1 0 = 1 →
        twoKeys.err cost S (fun _ (_ : Unit) => 0) (fun _ _ => 0) = 1 := fun cost c0 c1 => by
      have : ∀ c a, ∑ᶠ t, cost (pr (twoKeys.pass c a) fun ω => twoKeys.view S c a ω = t)
          (pr (fun _ : Unit => (0 : ℝ)) fun _ => 0 = t) = 1 := fun c a => by
        rw [finsum_eq_single _ (twoKeys.view S c a ()) fun t ht => by simp [pr, ht.symm, c0]]
        simpa [pr, twoKeys] using c1
      simp only [ShortRun.err, this]; simp [twoKeys]
    exact ⟨one _ (by simp [costH]) (by simp [costH]), one _ (by simp [costL]) (by simp [costL])⟩

theorem stock_moments : let val : Fin 9 → ℝ := fun x => x - 4
    ∑ x, 1 / 9 * val x = 0 ∧ ∑ x, 1 / 9 * val x ^ 2 = √(20 / 3) ^ 2 ∧ ∑ x, 1 / 9 * val x ^ 3 = 0 ∧
      ∑ x, 1 / 9 * val x ^ 4 ≤ 3 * √(20 / 3) ^ 4 := by
  have e : √(20 / 3) ^ 2 = (20 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [show √(20 / 3) ^ 4 = (√(20 / 3) ^ 2) ^ 2 by ring, e]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

end LowerBounds.Joint.Witness
