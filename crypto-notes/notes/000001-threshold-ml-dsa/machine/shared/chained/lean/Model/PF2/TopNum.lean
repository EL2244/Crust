import Model.PF2.Defs
namespace E2E.PF2
open Skel

/-- The loss at the pool of keys. -/
def poolLoss (n qH qM : Nat) : Rat :=
  ((qH + 98 * qM + 3 + 0 : Nat) : Rat) * (((n : Rat) + 1) / 2 ^ 323) + qM * (1 / 2 ^ 339) + ((n : Rat) + 1) ^ 2 / 2 ^ 307

theorem cast_le {a b : Nat} (h : a ≤ b) {p : Rat} (hp : 0 ≤ p) : (a : Rat) * p ≤ (b : Rat) * p :=
  Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) hp
theorem poolLoss_nonneg (n qH qM : Nat) : 0 ≤ poolLoss n qH qM := by
  have n1 : (0 : Rat) ≤ (n : Rat) + 1 := Rat.add_nonneg Rat.natCast_nonneg zero_le_one'
  exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (div_nonneg' n1 (Rat.pow_nonneg (by decide))))
    (Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel))) (div_nonneg' (Rat.pow_nonneg n1) (Rat.pow_nonneg (by decide)))

theorem pool_le (n qH qM : Nat) : poolLoss n qH qM ≤
    ((qH : Rat) + 512 * qM + 1) * (n + 1) / 2 ^ 322 + ((n : Rat) + 1) ^ 2 / 2 ^ 306 := by
  have p0 : (0 : Rat) ≤ 1 / 2 ^ 339 := by decide +kernel
  have e1 : ((2 : Rat) ^ 323)⁻¹ = 65536 * (1 / 2 ^ 339) := by decide +kernel
  have e2 : ((2 : Rat) ^ 307)⁻¹ = 4294967296 * (1 / 2 ^ 339) := by decide +kernel
  have e3 : ((2 : Rat) ^ 322)⁻¹ = 131072 * (1 / 2 ^ 339) := by decide +kernel
  have e4 : ((2 : Rat) ^ 306)⁻¹ = 8589934592 * (1 / 2 ^ 339) := by decide +kernel
  have h : (qH + 98 * qM + 3 + 0) * (n + 1) * 65536 + qM + (n + 1) * (n + 1) * 4294967296 ≤
      (qH + 512 * qM + 1) * (n + 1) * 131072 + (n + 1) * (n + 1) * 8589934592 := by
    have a : qM ≤ qM * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have b : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    simp only [Nat.add_mul, Nat.mul_assoc 98, Nat.mul_assoc 512] at a b ⊢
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
