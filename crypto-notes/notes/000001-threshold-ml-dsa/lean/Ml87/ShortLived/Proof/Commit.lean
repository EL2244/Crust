import Ml87.ShortLived.Commit
import Ml87.ShortLived.Statement.Game
import Ml87.Common.Tools.RingRot
-- A copy of `ShortLived.Proof.Commit` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Rounding to `b` bits commutes with negation and with rotations -/
noncomputable section
namespace ShortLived
open Common Classical Function

/-- For odd `Q`, the roundings of `N v/Q` and `N (Q - v)/Q` add up to `N`, since neither is a tie. -/
theorem round_add_round (N Q v : ℕ) (hQ : Q % 2 = 1) (hv : v ≤ Q) :
    (2 * N * v + Q) / (2 * Q) + (2 * N * (Q - v) + Q) / (2 * Q) = N := by
  have hD : 0 < 2 * Q := by omega
  have hsum : (2 * N * v + Q) + (2 * N * (Q - v) + Q) = 2 * Q * (N + 1) := by
    obtain ⟨u, rfl⟩ : ∃ u, Q = v + u := ⟨Q - v, by omega⟩
    rw [Nat.add_sub_cancel_left]; ring
  have hodd : (2 * N * v + Q) % 2 = 1 := by rw [mul_assoc]; omega
  generalize 2 * N * v + Q = X at hsum hodd ⊢
  generalize 2 * N * (Q - v) + Q = Y at hsum ⊢
  have hXm : X % (2 * Q) ≠ 0 := fun h => by
    have : 2 ∣ X := Dvd.dvd.trans (Dvd.intro Q rfl) (Nat.dvd_of_mod_eq_zero h)
    omega
  have hmod : (X % (2 * Q) + Y % (2 * Q)) % (2 * Q) = 0 := by rw [← Nat.add_mod, hsum, Nat.mul_mod_right]
  have hle : 2 * Q ≤ X % (2 * Q) + Y % (2 * Q) := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)
  have hdiv := Nat.add_div hD (a := X) (b := Y)
  rw [hsum, Nat.mul_div_cancel_left _ hD, if_pos hle] at hdiv
  omega

/-- Rounding commutes with negation, coefficient by coefficient. -/
theorem encC_neg (b : ℕ) (x : Fq) :
    (((2 ^ (b + 1) * (-x).val + q) / (2 * q) : ℕ) : ZMod (2 ^ b)) =
      -(((2 ^ (b + 1) * x.val + q) / (2 * q) : ℕ) : ZMod (2 ^ b)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [neg_zero, ZMod.val_zero, mul_zero, zero_add, Nat.div_eq_of_lt (by norm_num), Nat.cast_zero, neg_zero]
  have key := round_add_round (2 ^ b) q x.val (by norm_num) (ZMod.val_lt x).le
  rw [ZMod.neg_val, if_neg hx, eq_neg_iff_add_eq_zero, ← Nat.cast_add, add_comm, pow_succ', key]
  exact ZMod.natCast_self (2 ^ b)

/-- `Enc_b(X^g w) = X^g Enc_b(w)`. -/
theorem enc_rot (b : ℕ) (g : ZMod 512) (w : Vec 8 Fq) : enc b (rot g w) = rot g (enc b w) := by
  funext i
  rw [Negacyclic.rot_apply]
  unfold enc
  rw [Negacyclic.rot_apply]
  split_ifs
  · exact encC_neg b _
  · rfl
/-- `Ā X^g s = X^g Ā s`. -/
theorem image_rotP (A : Mat) (g : ZMod 512) (s : Pair) : image A (rotP g s) = rot g (image A s) := image_rot A g s
/-- The value that a nonce shows after its rotation is the rotation of its commitment. -/
theorem enc_image_rotP (b : ℕ) (A : Mat) (g : ZMod 512) (y : Pair) :
    enc b (image A (rotP g y)) = rot g (enc b (image A y)) := by rw [image_rotP, enc_rot]
end ShortLived
