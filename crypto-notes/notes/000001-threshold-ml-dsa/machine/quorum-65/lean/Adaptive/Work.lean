import Adaptive.Num
import Adaptive.Priced
import Moulin.Work
import Model.AM.Now
/-! The terms beside the advantages under adaptive corruption, against the work. -/
namespace Threshold.Moulin
set_option exponentiation.threshold 600
/-- A committee that fits has at most 2^127 sets. -/
theorem sets_le {c : Com} (h : c.Fit) : sets c.N c.spare ≤ 2 ^ 127 := by
  have : c.N ≤ 128 ∧ c.spare ≤ 63 := by unfold Com.Fit Com.least at h; unfold Com.spare; omega
  rw [sets_eq]
  exact Nat.le_trans (E2E.AD.B_mono this.1 _) (Nat.le_trans (E2E.AD.UB.B_more _ this.2) E2E.AD.UB.B_half)
theorem workA {γ : Rat} {z : Size} {e ν c : Nat} (h1 : z.u ≤ z.n) (h2 : z.all e ≤ 2 ^ 252) (h3 : ν ≤ 2 ^ 127) (hn : z.n ≤ 2 ^ 59)
    (hd : c ≤ 2 ^ 11 * z.n) (f : c * γ ≤ 1 / 2 ^ 232) (hγ : γ ≤ 1 / 2 ^ 253) :
    21 / 20 * (z.g * (1 / 2 ^ 195 + seeds (z.all e) z.n + tieLoss (z.all e)) + deltaA γ (z.all e) (z.n + e) c + 2 * checks z ν +
      (z.all e : Rat) ^ 2 / 2 ^ 512) ≤ (z.g / 2 ^ 194 + z.all e * (1 / 2 ^ 252 + z.g / 2 ^ 259)) := by
  have l := Rat.mul_le_mul_of_nonneg_left (work_key (n := z.n) (by unfold Size.all; omega) h2 (by omega)) (Rat.natCast_nonneg (a := z.g))
  generalize 1 / 2 ^ 195 + seeds (z.all e) z.n + tieLoss (z.all e) = x at *
  have a : ((2 ^ 34 * (z.n + e + 1) : Nat) : Rat) ≤ z.all e := Rat.natCast_le_natCast.2 (by unfold Size.all; omega)
  have b := Rat.natCast_le_natCast.2 h2; have d := Rat.natCast_le_natCast.2 h3; have i := Rat.natCast_le_natCast.2 h1
  have j := Rat.natCast_le_natCast.2 hd
  have y : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  simp only [deltaA, checks, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at a b d j ⊢
  have s1 := Rat.mul_le_mul_of_nonneg_left b (y (z.all e))
  have s2 := Rat.mul_le_mul_of_nonneg_left d (y z.u)
  have s3 := Rat.mul_le_mul_of_nonneg_left f (y z.n)
  have s4 := Rat.mul_le_mul_of_nonneg_left f (y e)
  have s5 := Rat.mul_le_mul_of_nonneg_left f (y c)
  have s6 := Rat.mul_le_mul_of_nonneg_left hγ (Rat.mul_nonneg (y (z.all e)) (y (z.all e)))
  have := y e; have := y z.u
  grind
theorem ar_workA {x g e a s t k d c v w : Rat} (h : x ≤ 21 / 20 * (g * (e + a + s) + c + 0 + k + d)) (l : 21 / 20 * (g * (a + s + t) + d + 2 * c + v) ≤ w)
    (t0 : 0 ≤ g * t) (c0 : 0 ≤ c) (v0 : 0 ≤ v) : x ≤ 21 / 20 * (g * e + k) + w := by grind
theorem pricedA_of {code red} (h : SecureA code red) : PricedA code red := fun W A z _ hW hq u a b c d =>
  ar_workA (h W A z _ _ hW).1.1 (workA u hq (Nat.le_refl _) hW.2.2.2.1 (few_ciphertexts a b) c d) (tie_nn ..)
    (Skel.div_nonneg' (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg (by decide))) (part_nn ..).2
end Threshold.Moulin
