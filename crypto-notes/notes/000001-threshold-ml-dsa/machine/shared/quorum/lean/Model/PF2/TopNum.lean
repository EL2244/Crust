import Model.PF2.Defs
namespace E2E.PF2
open Skel

/-- The loss at each of the two pools. -/
def poolLoss (n qH qM : Nat) : Rat :=
  ((qH + 101 * qM + 3 : Nat) : Rat) * (((n : Rat) + 1) / 2 ^ 325) + (128 * qM : Nat) * (1 / 2 ^ 339) + ((n : Rat) + 1) ^ 2 / 2 ^ 308

theorem cast_le {a b : Nat} (h : a ≤ b) {p : Rat} (hp : 0 ≤ p) : (a : Rat) * p ≤ (b : Rat) * p :=
  Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) hp
theorem poolLoss_nonneg (n qH qM : Nat) : 0 ≤ poolLoss n qH qM := by
  have n1 : (0 : Rat) ≤ (n : Rat) + 1 := Rat.add_nonneg Rat.natCast_nonneg zero_le_one'
  exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (div_nonneg' n1 (Rat.pow_nonneg (by decide))))
    (Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel))) (div_nonneg' (Rat.pow_nonneg n1) (Rat.pow_nonneg (by decide)))

theorem pool_le (n qH qM : Nat) : 2 * poolLoss n qH qM ≤
    ((qH : Rat) + 512 * qM + 1) * (n + 1) / 2 ^ 324 + ((n : Rat) + 1) ^ 2 / 2 ^ 306 := by
  have p0 : (0 : Rat) ≤ 1 / 2 ^ 339 := by decide +kernel
  have e1 : ((2 : Rat) ^ 325)⁻¹ = 16384 * (1 / 2 ^ 339) := by decide +kernel
  have e2 : ((2 : Rat) ^ 308)⁻¹ = 2147483648 * (1 / 2 ^ 339) := by decide +kernel
  have e3 : ((2 : Rat) ^ 324)⁻¹ = 32768 * (1 / 2 ^ 339) := by decide +kernel
  have e4 : ((2 : Rat) ^ 306)⁻¹ = 8589934592 * (1 / 2 ^ 339) := by decide +kernel
  have h : (qH + 101 * qM + 3) * (n + 1) * 32768 + 256 * qM + (n + 1) * (n + 1) * 4294967296 ≤
      (qH + 512 * qM + 1) * (n + 1) * 32768 + (n + 1) * (n + 1) * 8589934592 := by
    have a : qM ≤ qM * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have b : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    simp only [Nat.add_mul, Nat.mul_assoc 101, Nat.mul_assoc 512] at a b ⊢
    generalize qM * (n + 1) = u at *
    generalize qH * (n + 1) = v at *
    generalize n * (n + 1) = w at *
    omega
  have c := cast_le h p0
  unfold poolLoss
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at c ⊢
  rw [Rat.div_def ((n : Rat) + 1), Rat.div_def (((n : Rat) + 1) ^ 2), Rat.div_def (((n : Rat) + 1) ^ 2), Rat.div_def (_ * _), e1, e2, e3, e4]
  generalize (1 : Rat) / 2 ^ 339 = p at *
  grind

end E2E.PF2
