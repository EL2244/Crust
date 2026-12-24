import Model.Reject.Chi1
set_option exponentiation.threshold 400
namespace Rej.ChiAux

theorem check_true : check = true := by decide +kernel

theorem quad_le : quadS (allN tabN) 110 * 10 ^ 8 ≤ 52182175 * 2 ^ 298 := by
  have h := check_true
  unfold check at h
  rw [force_eq, force_eq, Nat.ble_eq] at h
  have e := quadL_eq (allN tabN) 110 0
  rw [Nat.zero_add] at e
  rw [← e]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.div_mul_le_self _ _)

end Rej.ChiAux
