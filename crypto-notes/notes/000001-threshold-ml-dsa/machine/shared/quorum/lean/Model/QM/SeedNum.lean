import Model.QM.GameF
namespace E2E.QM
open MM Fields Classical Skel Skel.Q
set_option exponentiation.threshold 3000

def hidT (n u Q : Nat) : Rat := (((u : Rat) + 1) ^ 2 / 2 ^ 316 + Q / 2 ^ 323) * (n + 1)
/-- Programming of the points of Pick, hidden late coins and keys, and keys that meet, for n blocks. -/
def seedQ (n u qH qM : Nat) : Rat := (qM : Rat) / 2 ^ 216 + qM * ((qH + 1280 * qM + 12 : Nat) : Rat) / 2 ^ 279 +
  hidT n u (qH + 1280 * qM + 12) + ((n : Rat) + 1) ^ 2 / 2 ^ 306
/-- Collisions of H found with superposition calls, and the terms of late coins. -/
def coll (n u qH qM : Nat) : Rat := 4 * ((qH + 1280 * qM + 12 : Nat) : Rat) ^ 3 / 2 ^ 512 + seedQ n u qH qM

theorem natNN (k : Nat) : (0 : Rat) ≤ k := Rat.natCast_nonneg
theorem add2 {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by grind
theorem eps_pos (q : Nat) : (0 : Rat) < (64 * ((q : Rat) + 1))⁻¹ :=
  Rat.inv_pos.2 (Rat.mul_pos (by decide) (by have := natNN q; grind))
theorem fac_le (q : Nat) : (1 + (64 * ((q : Rat) + 1))⁻¹) ^ q ≤ 64 / 63 := by
  have p := eps_pos q
  have q0 := natNN q
  have e : (64 * ((q : Rat) + 1)) * (64 * ((q : Rat) + 1))⁻¹ = 1 :=
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos (by decide) (by grind)))
  have b := bernoulli (Rat.le_of_lt p) q
  have z : (0 : Rat) ≤ (1 + (64 * ((q : Rat) + 1))⁻¹) ^ q := Rat.pow_nonneg (by grind)
  generalize (64 * ((q : Rat) + 1))⁻¹ = x at *
  have h : (63 : Rat) / 64 ≤ 1 - q * x := by grind
  have := Rat.mul_le_mul_of_nonneg_left h z
  grind
theorem hid_le {q m Q : Nat} (n u : Nat) (h2 : q + 101 * m + 3 ≤ Q) : 2 * hidL (64 * ((u : Rat) + 1))⁻¹ n u q m ≤ hidT n u Q := by
  unfold hidL hidT
  rw [Rat.inv_inv]
  have a2 : ((q + 101 * m + 3 : Nat) : Rat) ≤ Q := Rat.natCast_le_natCast.2 h2
  have a3 : ((128 * m : Nat) : Rat) ≤ Q + Q := by
    have := Rat.natCast_le_natCast.2 (show 128 * m ≤ Q + Q by omega); rwa [Rat.natCast_add] at this
  have u0 := natNN u; have n0 := natNN n; have y0 := natNN Q
  generalize ((q + 101 * m + 3 : Nat) : Rat) = w at *
  generalize ((128 * m : Nat) : Rat) = t at *
  have b1 := Rat.mul_le_mul_of_nonneg_right a2 n0
  have b2 := Rat.mul_nonneg u0 n0
  have b3 := Rat.mul_nonneg y0 n0
  grind
theorem hidT_nonneg (n u Q : Nat) : 0 ≤ hidT n u Q :=
  have d : ∀ (x : Rat) (k : Nat), 0 ≤ x → 0 ≤ x / 2 ^ k := fun _ _ h => div_nonneg' h (Rat.pow_nonneg (by decide))
  Rat.mul_nonneg (Rat.add_nonneg (d _ _ (Rat.pow_nonneg (Rat.add_nonneg (natNN u) (by decide)))) (d _ _ (natNN _))) (Rat.add_nonneg (natNN n) (by decide))
theorem meet_le (n : Nat) : 1 / 2 ^ 2800 + 3 * meetL n ≤ ((n : Rat) + 1) ^ 2 / 2 ^ 306 := by
  unfold meetL
  have n0 := natNN n
  have e : ((n : Rat) + 1) ^ 2 = (n + 1) * (n + 1) := by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  have := Rat.mul_nonneg n0 n0
  have c : (1 / 2 ^ 2800 : Rat) ≤ 1 / 2 ^ 308 := by decide +kernel
  rw [e]
  generalize (1 / 2 ^ 2800 : Rat) = w at *
  grind
theorem meetL_nonneg (n : Nat) : 0 ≤ meetL n :=
  div_nonneg' (Rat.pow_nonneg (Rat.add_nonneg (natNN n) (by decide))) (Rat.pow_nonneg (by decide))
theorem hidL_nonneg {e : Rat} (he : 0 < e) (n u q m : Nat) : 0 ≤ hidL e n u q m :=
  Rat.add_nonneg (Rat.mul_nonneg (Rat.add_nonneg (Rat.mul_nonneg (inv_add_nn he) (Rat.mul_nonneg (by decide) (natNN _))) (natNN _))
    (div_nonneg' (Rat.add_nonneg (natNN n) (by decide)) (Rat.pow_nonneg (by decide))))
    (Rat.mul_nonneg (natNN _) (div_nonneg' (by decide) (Rat.pow_nonneg (by decide))))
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
theorem absorb {eps x z g κ₀ a₀ κ a e r d m w : Rat} (h1 : eps ≤ 31 / 30 * (x + g * d) + g * m + z)
    (h2 : x ≤ g * (κ₀ * e + a₀ + r)) (g0 : 0 ≤ g) (k1 : 1 ≤ κ₀) (k2 : 31 / 30 * κ₀ ≤ κ) (k3 : 31 / 30 * a₀ ≤ a)
    (e0 : 0 ≤ e) (r0 : 0 ≤ r) (d0 : 0 ≤ d) (m0 : 0 ≤ m) (hw : r + d + m ≤ w) : eps ≤ g * (κ * (e + w) + a) + z := by
  have s1 := Rat.mul_le_mul_of_nonneg_right k2 e0
  have s2 := Rat.mul_le_mul_of_nonneg_right (show 31 / 30 ≤ κ by grind) (show 0 ≤ w by grind)
  have s3 : 31 / 30 * (κ₀ * e + a₀ + r + d) + m ≤ κ * (e + w) + a := by grind
  have s4 := Rat.mul_le_mul_of_nonneg_left s3 g0
  grind
theorem ar_w {t a b c d m a' c' m' : Rat} (h1 : a ≤ a' + b) (h2 : c ≤ c') (h3 : t + m ≤ m') : t + (a + c) + d + m ≤ c' + (a' + b + d + m') := by grind
theorem coll_nonneg (n u qH qM : Nat) : 0 ≤ coll n u qH qM := by
  have d : ∀ (x : Rat) (k : Nat), 0 ≤ x → 0 ≤ x / 2 ^ k := fun x k h => div_nonneg' h (Rat.pow_nonneg (by decide))
  have n1 : (0 : Rat) ≤ n + 1 := Rat.add_nonneg (natNN n) (by decide)
  exact Rat.add_nonneg (d _ _ (Rat.mul_nonneg (by decide) (Rat.pow_nonneg (natNN _)))) (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg
    (d _ _ (natNN _)) (d _ _ (Rat.mul_nonneg (natNN _) (natNN _)))) (hidT_nonneg ..))
    (d _ _ (Rat.pow_nonneg n1)))

end E2E.QM
