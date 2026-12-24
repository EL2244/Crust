import Moulin.Priced
/-! The terms beside the advantages, against the work W. -/
namespace Threshold.Moulin
set_option exponentiation.threshold 600
theorem few_ciphertexts {k r n : Nat} (h : k + r ≤ n) (hc : k * r ≤ 2 ^ 24) : k * r ≤ 2 ^ 11 * n := by
  have a : 4 * (k * r) ≤ n * n := Nat.le_trans (by
    rcases Nat.le_total k r with l | l <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l <;> grind) (Nat.mul_le_mul h h)
  by_cases e : n ≤ 2 ^ 13
  · have := Nat.mul_le_mul_right n e; omega
  · omega
/-- The terms of one start of a key generation. -/
theorem work_key {W n : Nat} (h1 : 2 ^ 33 * (n + 1) ≤ W) (h2 : W ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59 + 2 ^ 7) :
    21 / 20 * (1 / 2 ^ 195 + seeds W n + tieLoss W) ≤ 1 / 2 ^ 194 + W / 2 ^ 259 := by
  have a := Rat.natCast_le_natCast.2 h1; have b := Rat.natCast_le_natCast.2 h2; have d := Rat.natCast_le_natCast.2 hn
  have z : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have w : (0 : Rat) ≤ W := Rat.natCast_nonneg
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at a b d
  have s1 := Rat.mul_le_mul_of_nonneg_left b w
  have s2 := Rat.mul_le_mul_of_nonneg_left d w
  have s3 := Rat.mul_le_mul_of_nonneg_left d z
  simp only [seeds, tieLoss]
  grind
/-- Classical queries, all static statements and those on output. -/
theorem work {γ : Rat} {W n c g : Nat} (h1 : 2 ^ 33 * (n + 1) ≤ W) (h2 : W ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59 + 2 ^ 7) (hd : c ≤ 2 ^ 11 * n)
    (hc : c * γ ≤ 1 / 2 ^ 232) (hγ : γ ≤ 1 / 2 ^ 232) :
    21 / 20 * (g * (1 / 2 ^ 195 + seeds W n + tieLoss W) + delta γ W n c + n / 2 ^ 384 + (W / 2 ^ 256 + (W : Rat) ^ 2 / 2 ^ 512)) ≤
      (g / 2 ^ 194 + W * (1 / 2 ^ 253 + g / 2 ^ 259)) := by
  have a := Rat.natCast_le_natCast.2 h1; have b := Rat.natCast_le_natCast.2 h2; have d := Rat.natCast_le_natCast.2 hn
  have f := Rat.natCast_le_natCast.2 hd
  have z : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have w : (0 : Rat) ≤ W := Rat.natCast_nonneg
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at a b d f
  have s1 := Rat.mul_le_mul_of_nonneg_left b w
  have s2 := Rat.mul_le_mul_of_nonneg_left d w
  have s3 := Rat.mul_le_mul_of_nonneg_left hc (Rat.natCast_nonneg (a := c))
  have s4 := Rat.mul_le_mul_of_nonneg_left hc z
  have s5 := Rat.mul_le_mul_of_nonneg_left hγ (Rat.mul_nonneg w z)
  have l := Rat.mul_le_mul_of_nonneg_left (work_key h1 h2 hn) (Rat.natCast_nonneg (a := g))
  generalize 1 / 2 ^ 195 + seeds W n + tieLoss W = x at *
  simp only [delta]
  grind
/-- Calls in superposition. -/
theorem workQ {γ : Rat} {s W n c g : Nat} (h1 : s + 2 ^ 32 * (n + 1) ≤ W) (h2 : W ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (hc : c ≤ 2 ^ 24) (hγ : γ ≤ 1 / 2 ^ 235) :
    21 / 20 * (21 / 20 * g * (1 / 2 ^ 194) + deltaQ γ s W n c g) ≤ (W : Rat) ^ 2 * (1 / 2 ^ 246 + g / 2 ^ 252) := by
  have a := Rat.natCast_le_natCast.2 h1; have b := Rat.natCast_le_natCast.2 h2; have d := Rat.natCast_le_natCast.2 hn
  have e := Rat.natCast_le_natCast.2 hc
  have z : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have w : (0 : Rat) ≤ W := Rat.natCast_nonneg
  have y : (0 : Rat) ≤ s := Rat.natCast_nonneg
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at a b d e
  have v := Rat.mul_nonneg w w
  have s1 := Rat.mul_le_mul_of_nonneg_left b v
  have s3 := Rat.mul_le_mul_of_nonneg_left a w
  have s4 := Rat.mul_le_mul_of_nonneg_left a z
  have s5 := Rat.mul_nonneg z z
  have s6 := Rat.mul_nonneg w z
  have s7 := Rat.mul_nonneg w y
  have s8 := Rat.mul_nonneg z y
  have t1 := Rat.mul_le_mul_of_nonneg_left e z
  have t2 := Rat.mul_le_mul_of_nonneg_left e (Rat.natCast_nonneg (a := c))
  have c0 : (0 : Rat) ≤ c := Rat.natCast_nonneg
  have t3 := Rat.mul_le_mul_of_nonneg_left hγ (Rat.mul_nonneg c0 c0)
  have t4 := Rat.mul_le_mul_of_nonneg_left hγ (Rat.mul_nonneg z c0)
  have t5 := Rat.mul_le_mul_of_nonneg_left hγ s6
  have u : (s : Rat) + 1 ≤ W := by grind
  have u1 : ((s : Rat) + 1) ^ 2 ≤ W * W := by
    have := Rat.mul_le_mul_of_nonneg_left u (show 0 ≤ (s : Rat) + 1 by grind); have := Rat.mul_le_mul_of_nonneg_left u w; grind
  have u2 := Rat.mul_le_mul_of_nonneg_left u1 z
  have u3 := Rat.mul_le_mul_of_nonneg_left d v
  have k : 21 / 20 * (21 / 20 * (1 / 2 ^ 194) + (W : Rat) ^ 3 / 2 ^ 509 + seedsQ s W n) ≤ (W : Rat) ^ 2 / 2 ^ 252 := by
    simp only [seedsQ]; generalize ((s : Rat) + 1) ^ 2 = p at *; grind
  have l := Rat.mul_le_mul_of_nonneg_left k (Rat.natCast_nonneg (a := g))
  simp only [deltaQ]
  generalize seedsQ s W n = x at *
  grind
theorem part_nn (x k : Nat) : (0 : Rat) ≤ x / 2 ^ k ∧ (0 : Rat) ≤ (x : Rat) ^ 2 / 2 ^ k :=
  ⟨Skel.div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)), Skel.div_nonneg' (Rat.pow_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg (by decide))⟩
theorem tie_nn (g x : Nat) : 0 ≤ g * tieLoss x := Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg (by decide +kernel) (part_nn ..).1)
theorem ar_work {x g e a s t k d u v w : Rat} (h : x ≤ 21 / 20 * (g * (e + a + s) + k + d)) (l : 21 / 20 * (g * (a + s + t) + d + u + v) ≤ w)
    (t0 : 0 ≤ g * t) (u0 : 0 ≤ u) (v0 : 0 ≤ v) : x ≤ 21 / 20 * (g * e + k) + w := by grind
theorem priced_of {code red} (h : Secure code red) : Priced code red := fun W A q n k r g _ hW hγ hq hn a b c d h0 h1 h2 h3 h4 =>
  ar_work (h W A q n k r g _ hW hγ (Nat.le_trans (Nat.le_add_right ..) hq) hn h0 h1 h2 h3 h4).1
    (work (Nat.le_add_left ..) hq (by omega) (few_ciphertexts a b) c d) (tie_nn ..) (part_nn ..).1 (Rat.add_nonneg (part_nn ..).1 (part_nn ..).2)
theorem ar_workQ {x g e a k d w : Rat} (h : x ≤ 21 / 20 * (g * (e + a) + k + d)) (l : 21 / 20 * (g * a + d) ≤ w) : x ≤ 21 / 20 * (g * e + k) + w := by grind
theorem pricedQ_of {code red} (h : SecureQ code red) : PricedQ code red := fun G W A q n k r g _ hW hγ hq hn a b hA h0 h1 h2 h3 h4 =>
  (h G W A q n k r g _ hW hγ (Nat.le_trans (Nat.le_add_right ..) hq) hn hA h0 h1 h2 h3 h4).1.imp fun _ x z c d => (x z c d).imp fun _ y z' e f =>
    ar_workQ (y z' e f) (workQ (Nat.le_refl _) hq hn a b)
end Threshold.Moulin
