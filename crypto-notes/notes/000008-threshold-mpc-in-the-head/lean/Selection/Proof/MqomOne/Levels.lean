import Selection.Proof.MqomOne.Clash
import Selection.Spec.MqomOne.Levels
/-! The values for the six sets. -/
namespace Selection.MqomOne
open Selection.Mqom

set_option exponentiation.threshold 500 in
theorem levels : Levels := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun qp hq => ?_⟩
  have h0 : (0 : Rat) ≤ qp := Rat.natCast_nonneg
  have h1 : (qp : Rat) ≤ 2 ^ 64 := by exact_mod_cast hq
  have h3 (k : Nat) : (qp : Rat) ^ k ≤ (2 ^ 64) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := Rat.mul_le_mul_of_nonneg_right ih h0
      have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.pow_nonneg (n := k) (show (0 : Rat) ≤ 2 ^ 64 by decide))
      rw [Rat.pow_succ, Rat.pow_succ (2 ^ 64)]; grind
  have h4 := Ratio.choose_le qp 5
  have h5 := h3 5
  have h6 := h3 2
  rw [show factorial 5 = 120 from rfl] at h4
  generalize (qp : Rat) ^ 5 = x at *
  generalize (qp : Rat) ^ 2 = y at *
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Params.tau, Params.ell, depth]
  push_cast at *
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> grind

end Selection.MqomOne
