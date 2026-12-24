/-! The terms of programming H beyond 2^129 calls. -/
namespace Lighter
set_option exponentiation.threshold 600
def overH (q : Nat) : Rat := if q ≤ 2 ^ 129 then 0 else q / 2 ^ 438
def lossH (q : Nat) : Rat := 1 / 2 ^ 310 + overH q
theorem overH_le {q Q : Nat} (h : q ≤ Q) : 0 ≤ overH q ∧ 2 * overH q ≤ Q / 2 ^ 437 := by
  have a : (q : Rat) ≤ Q := Rat.natCast_le_natCast.2 h
  have z : (0 : Rat) ≤ q := Rat.natCast_nonneg
  unfold overH; split <;> grind
theorem lossH_nn (q : Nat) : 0 ≤ lossH q := Rat.add_nonneg (by decide +kernel) (overH_le (Nat.le_refl q)).1
theorem overH_small {q : Nat} (h : q ≤ 2 ^ 129) (a : Rat) : a + 2 * overH q = a := by rw [overH, if_pos h, Rat.mul_zero, Rat.add_zero]
theorem le_lossH (q : Nat) : (q : Rat) * (1 / 2 ^ 440) + 1 / 2 ^ 440 ≤ lossH q ∧ ((2 ^ 66 * (20 * (q + 2 ^ 76)) : Nat) : Rat) * (1 / 2 ^ 512) ≤ lossH q := by
  have z : (0 : Rat) ≤ q := Rat.natCast_nonneg
  simp only [lossH, overH, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
  split
  · next h =>
    have a : (q : Rat) ≤ 2 ^ 129 := by have := Rat.natCast_le_natCast.2 h; rwa [Rat.natCast_pow] at this
    grind
  · grind
theorem two_lossH (q : Nat) {v : Rat} (h : v ≤ 1 / 2 ^ 301) : lossH q + lossH q + v ≤ 1 / 2 ^ 300 + 2 * overH q := by unfold lossH; grind
theorem shiftH {x y φ a e : Rat} (h : x + y + φ ≤ a) : x + (y + e) + φ ≤ a + e := by grind
theorem midH (x a s t : Rat) : x + a + (s + t) = x + (a + t) + s := by grind
end Lighter
