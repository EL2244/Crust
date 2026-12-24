import Mathlib
namespace Refine.MoulinMajorityFull

theorem fp_estimate {x e : ℕ} (hx : x < 2 ^ 100) (he : e = x / 2 ^ 40 * 1230984925218424036 / 2 ^ 64) :
    e * 16476570255361 ≤ x ∧ x < e * 16476570255361 + 2 * 16476570255361 := by
  set x1 := x / 2 ^ 40 with hx1
  have a1 : x1 * 2 ^ 40 ≤ x := Nat.div_mul_le_self x _
  have a2 : x < x1 * 2 ^ 40 + 2 ^ 40 := by have := Nat.lt_div_mul_add (a := x) (b := 2 ^ 40) (by norm_num); linarith
  have a3 : x1 < 2 ^ 60 := by rw [hx1]; exact Nat.div_lt_of_lt_mul (by norm_num; omega)
  have b1 : e * 2 ^ 64 ≤ x1 * 1230984925218424036 := by rw [he]; exact Nat.div_mul_le_self _ _
  have b2 : x1 * 1230984925218424036 < e * 2 ^ 64 + 2 ^ 64 := by
    have := Nat.lt_div_mul_add (a := x1 * 1230984925218424036) (b := 2 ^ 64) (by norm_num); rw [he]; linarith
  constructor <;> nlinarith

theorem fp_fold {x : ℕ} (hx : x < 2 ^ 120) :
    x / 2 ^ 64 * 4406634015402 + x % 2 ^ 64 < 2 ^ 100 ∧
      (x / 2 ^ 64 * 4406634015402 + x % 2 ^ 64) % 16476570255361 = x % 16476570255361 := by
  have h1 : x / 2 ^ 64 < 2 ^ 56 := Nat.div_lt_of_lt_mul (by norm_num; omega)
  have h2 : x % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  refine ⟨by nlinarith, ?_⟩
  have hw : (4406634015402 : ℕ) ≡ 2 ^ 64 [MOD 16476570255361] := by decide
  conv_rhs => rw [← Nat.div_add_mod x (2 ^ 64)]
  exact (Nat.ModEq.add_right _ (Nat.ModEq.mul_left _ hw)).trans (by rw [mul_comm])

theorem fq_estimate {x k : ℕ} (hx : x < 2 ^ 64) (h : k = x * 2201172575745 / 2 ^ 64) :
    k * 8380417 ≤ x ∧ x < k * 8380417 + 2 * 8380417 := by
  have a := Nat.div_mul_le_self (x * 2201172575745) (2 ^ 64)
  have b := Nat.lt_div_mul_add (a := x * 2201172575745) (b := 2 ^ 64) (by decide)
  rw [← h] at a b
  constructor <;> nlinarith

end Refine.MoulinMajorityFull
