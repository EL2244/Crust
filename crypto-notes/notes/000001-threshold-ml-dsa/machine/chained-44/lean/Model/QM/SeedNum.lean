import Model.QM.GameF
namespace E2E.QM
open MM Fields Classical Skel Skel.Q
set_option exponentiation.threshold 3000

/-- Programming of the points of Pick, hidden late coins and keys, and keys that meet, for n blocks. -/
def seedQ (n qH qM : Nat) : Rat := (qM : Rat) / 2 ^ 216 + qM * ((qH + 1792 * qM + 12 : Nat) : Rat) / 2 ^ 279 +
  ((qH + 1792 * qM + 12 : Nat) : Rat) ^ 2 * (n + 1) / 2 ^ 313 + ((n : Rat) + 1) ^ 2 / 2 ^ 306
/-- Collisions of H found with superposition calls, and the terms of late coins. -/
def coll (n qH qM : Nat) : Rat := 4 * ((qH + 1792 * qM + 12 : Nat) : Rat) ^ 3 / 2 ^ 512 + seedQ n qH qM

theorem natNN (k : Nat) : (0 : Rat) ≤ k := Rat.natCast_nonneg
theorem add2 {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by grind
theorem eps_pos (q : Nat) : (0 : Rat) < (128 * ((q : Rat) + 1))⁻¹ :=
  Rat.inv_pos.2 (Rat.mul_pos (by decide) (by have := natNN q; grind))
theorem fac_le (q : Nat) : (1 + (128 * ((q : Rat) + 1))⁻¹) ^ q ≤ 128 / 127 := by
  have p := eps_pos q
  have q0 := natNN q
  have e : (128 * ((q : Rat) + 1)) * (128 * ((q : Rat) + 1))⁻¹ = 1 :=
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos (by decide) (by grind)))
  have b := bernoulli (Rat.le_of_lt p) q
  have z : (0 : Rat) ≤ (1 + (128 * ((q : Rat) + 1))⁻¹) ^ q := Rat.pow_nonneg (by grind)
  generalize (128 * ((q : Rat) + 1))⁻¹ = x at *
  have h : (127 : Rat) / 128 ≤ 1 - q * x := by grind
  have := Rat.mul_le_mul_of_nonneg_left h z
  grind
theorem hid_le {q m Q : Nat} (n : Nat) (h1 : q + 1 ≤ Q) (h2 : q + 98 * m + 3 ≤ Q) :
    ((1 + ((128 * ((q : Rat) + 1))⁻¹)⁻¹) * (4 * q) + (q + 98 * m + 3 : Nat)) * (((n : Rat) + 1) / 2 ^ 323) + m * (1 / 2 ^ 339) ≤
      (Q : Rat) ^ 2 * (n + 1) / 2 ^ 313 := by
  rw [Rat.inv_inv]
  have a1 : (q : Rat) + 1 ≤ Q := by have := Rat.natCast_le_natCast.2 h1; rwa [Rat.natCast_add] at this
  have a2 : ((q + 98 * m + 3 : Nat) : Rat) ≤ Q := Rat.natCast_le_natCast.2 h2
  have a3 : (m : Rat) ≤ Q := Rat.natCast_le_natCast.2 (by omega)
  have q0 := natNN q; have n0 := natNN n; have m0 := natNN m
  generalize ((q + 98 * m + 3 : Nat) : Rat) = w at *
  generalize (q : Rat) = x at *
  generalize (Q : Rat) = y at *
  generalize (m : Rat) = u at *
  generalize (n : Rat) = v at *
  have y1 : 1 ≤ y := by grind
  have b1 := mul_le_mul' a1 (show x ≤ y by grind) (by grind) q0
  have b2 := Rat.mul_le_mul_of_nonneg_left y1 (show 0 ≤ y by grind)
  have c1 : (1 + 128 * (x + 1)) * (4 * x) + w ≤ 517 * (y * y) := by grind
  have c2 := Rat.mul_le_mul_of_nonneg_right c1 (show 0 ≤ v + 1 by grind)
  have c3 := Rat.mul_nonneg (show 0 ≤ y * y by grind) n0
  have e : y ^ 2 = y * y := by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  rw [e]
  grind
theorem meet_le (n : Nat) : 1 / 2 ^ 2800 + ((n : Rat) + 1) ^ 2 / 2 ^ 307 ≤ ((n : Rat) + 1) ^ 2 / 2 ^ 306 := by
  have n0 := natNN n
  have e : ((n : Rat) + 1) ^ 2 = (n + 1) * (n + 1) := by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  have := Rat.mul_nonneg n0 n0
  have c : (1 / 2 ^ 2800 : Rat) ≤ 1 / 2 ^ 307 := by decide +kernel
  rw [e]
  generalize (1 / 2 ^ 2800 : Rat) = w at *
  grind
theorem re_le {N m Q : Nat} (h : N ≤ Q) (h' : m ≤ Q) :
    reL (1 / 2 ^ 226) (1 / 2 ^ 512) 32 N (24 * m) ≤ (m : Rat) / 2 ^ 216 + m * (Q : Rat) / 2 ^ 279 := by
  have a : (N : Rat) ≤ Q := Rat.natCast_le_natCast.2 h
  have a' : (m : Rat) ≤ Q := Rat.natCast_le_natCast.2 h'
  have m0 := natNN m; have Q0 := natNN Q
  unfold reL
  rw [show ((1 : Rat) / 2 ^ 226)⁻¹ = (2 : Rat) ^ 226 by decide +kernel, Rat.natCast_mul 32, Rat.natCast_mul 24 m]
  have b := Rat.mul_le_mul_of_nonneg_left a m0
  have b' := Rat.mul_le_mul_of_nonneg_left a' m0
  have c := Rat.mul_nonneg m0 Q0
  rw [show ((24 : Nat) : Rat) = 24 from rfl, show ((32 : Nat) : Rat) = 32 from rfl]
  grind
theorem cb4_nonneg (q : Nat) : 0 ≤ cb4 q := Rat.mul_nonneg (by decide) (Rat.pow_nonneg Rat.natCast_nonneg)
theorem cb4_le {q Q : Nat} (h : q + 4 ≤ Q) : cb4 q * (1 / 2 ^ 512) ≤ 4 * (Q : Rat) ^ 3 / 2 ^ 512 := by
  have a := Rat.mul_le_mul_of_nonneg_left (pow_le_pow_left Rat.natCast_nonneg (Rat.natCast_le_natCast.2 h) 3) (show (0 : Rat) ≤ 4 by decide)
  have b := Rat.mul_le_mul_of_nonneg_right a (show (0 : Rat) ≤ ((2 : Rat) ^ 512)⁻¹ by decide +kernel)
  unfold cb4
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]; exact b
/-- The factor and the terms of the pool go into the constants. -/
theorem absorb {eps x z g κ₀ a₀ κ a e r d m w : Rat} (h1 : eps ≤ 128 / 127 * (x + g * d) + g * m + z)
    (h2 : x ≤ g * (κ₀ * e + a₀ + r)) (g0 : 0 ≤ g) (k1 : 1 ≤ κ₀) (k2 : 128 / 127 * κ₀ ≤ κ) (k3 : 128 / 127 * a₀ ≤ a)
    (e0 : 0 ≤ e) (r0 : 0 ≤ r) (d0 : 0 ≤ d) (m0 : 0 ≤ m) (hw : r + d + m ≤ w) : eps ≤ g * (κ * (e + w) + a) + z := by
  have s1 := Rat.mul_le_mul_of_nonneg_right k2 e0
  have s2 := Rat.mul_le_mul_of_nonneg_right (show 128 / 127 ≤ κ by grind) (show 0 ≤ w by grind)
  have s3 : 128 / 127 * (κ₀ * e + a₀ + r + d) + m ≤ κ * (e + w) + a := by grind
  have s4 := Rat.mul_le_mul_of_nonneg_left s3 g0
  grind
theorem ar_w {t a b c d m a' c' m' : Rat} (h1 : a ≤ a' + b) (h2 : c ≤ c') (h3 : t + m ≤ m') : t + (a + c) + d + m ≤ c' + (a' + b + d + m') := by grind
theorem coll_nonneg (n qH qM : Nat) : 0 ≤ coll n qH qM := by
  have d : ∀ (x : Rat) (k : Nat), 0 ≤ x → 0 ≤ x / 2 ^ k := fun x k h => div_nonneg' h (Rat.pow_nonneg (by decide))
  have n1 : (0 : Rat) ≤ n + 1 := Rat.add_nonneg (natNN n) (by decide)
  exact Rat.add_nonneg (d _ _ (Rat.mul_nonneg (by decide) (Rat.pow_nonneg (natNN _)))) (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg
    (d _ _ (natNN _)) (d _ _ (Rat.mul_nonneg (natNN _) (natNN _)))) (d _ _ (Rat.mul_nonneg (Rat.pow_nonneg (natNN _)) n1))) (d _ _ (Rat.pow_nonneg n1)))

end E2E.QM
