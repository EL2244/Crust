import Rust.Gen.Kem
import Proof.Verus.Aes
import Proof.Verus.Keccak

/-! # AES-128 and SHAKE256 of the Verus specification are those of note 000014 -/

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

/-! ## AES-128 with its key expansion -/

section
open Agree.Aes (added)

theorem x_pow_eq (n : Nat) : x_pow n = Standards.Fips197.pow 0x02 n := by
  induction n with
  | zero => rw [x_pow]; rfl
  | succ n ih =>
    have two : ∀ b, xtimes b = Standards.Fips197.mul b 0x02 := forall_bv8 (by
      simp only [Standards.Fips197.mul_eq_multiple]; decide +kernel)
    rw [x_pow, if_neg (by omega), asNat_eq (n := n) (by omega), ih, two, Standards.Fips197.pow]

theorem length_key_word {key : List (BitVec 8)} (hk : key.length = 16) (i : Nat) :
    (key_word key i).length = 4 := by
  rw [key_word]
  split
  · rw [subrange_eq key (i := 4 * i) (j := 4 * i + 4) (by omega) (by omega) (by omega) (by omega),
      Frodo.length_subrange (by omega)]
  · simp [xor_word, Seq.new]

theorem aes_eq {key inp : List (BitVec 8)} (hk : key.length = 16) (hi : inp.length = 16) :
    aes key inp = (Standards.Fips197.AES_128 (Frodo.as_block inp) (Frodo.as_block key)).toList := by
  have at4 (f) {r} (hr : r < 4) : nth r (Seq.new 4 f : List (BitVec 8)) = f r := by
    rw [new_eq (g := fun i => f i) fun _ _ => rfl, Frodo.nth_map_range _ hr]
  have get (j) {k : Int} {r : Nat} (h : k = r) (hr : r < 4) :
      Seq.index (key_word key j) k = nth r (key_word key j) :=
    index_eq _ h (by rw [length_key_word hk]; exact hr)
  have W (j) (hj : j < 44) {r} (hr : r < 4) :
      nth (4 * j + r) (schedule_128 key) = nth r (key_word key j) := by
    rw [schedule_128, new_eq (g := fun i => nth (i % 4) (key_word key (i / 4))) fun i _ => by
      rw [asNat_eq (n := i / 4) (by omega), get _ (r := i % 4) (by omega) (by omega)],
      Frodo.nth_map_range _ (by omega), show (4 * j + r) % 4 = r by omega,
      show (4 * j + r) / 4 = j by omega]
  have numbers := Agree.Aes.numbers_KEYEXPANSION (Nk := 4) (Nr := 10) (Frodo.as_block key)
    (nth · (schedule_128 key)) (fun i h => ?_) fun j h4 hj r hr => ?_
  · rw [aes, cipher_eq hi (by simp [schedule_128, Seq.new]), Frodo.cipher, Standards.Fips197.AES_128]
    refine congrArg (fun w => (Standards.Fips197.CIPHER _ 10 w).toList) ?_
    refine Vector.ext fun j hj => Vector.ext fun r hr => ?_
    rw [← numbers j hj r hr]
    simp [Frodo.as_schedule]
  · have := W (i / 4) (by omega) (Nat.mod_lt i (by decide))
    rw [Nat.div_add_mod, key_word, if_pos (by omega), subrange_eq key (i := 4 * (i / 4))
      (j := 4 * (i / 4) + 4) (by omega) (by omega) (by omega) (by omega), Frodo.subrange,
      Frodo.nth_drop, Frodo.nth_take _ (by omega), Nat.div_add_mod] at this
    simpa [Frodo.as_block] using this
  · have m := Nat.mod_lt (r + 1) (show 0 < 4 by decide)
    simp only [added, W j hj hr, W (j - 4) (by omega) hr, W (j - 1) (by omega) hr,
      W (j - 1) (by omega) m]
    rw [key_word, if_neg (by omega), asNat_eq (n := j - 1) (by omega),
      asNat_eq (n := j - 4) (by omega), xor_word, at4 _ hr, get _ rfl hr]
    congr 1
    split
    · rw [index_eq _ rfl (by simp [xor_word, Seq.new, hr]), xor_word, at4 _ hr,
        index_eq _ rfl (by simp [sub_word, Seq.new, hr]), sub_word, at4 _ hr,
        index_eq _ rfl (by simp [rot_word, Seq.new, hr]), rot_word, at4 _ hr,
        get _ (r := (r + 1) % 4) (by omega) m, index_eq _ rfl (by simp [rcon, Seq.new, hr]), rcon,
        at4 _ hr, asNat_eq (n := j / 4 - 1) (by omega), x_pow_eq, sbox_eq, Frodo.SBOX_eq]
      simp
    · rw [if_neg (by omega), get _ rfl hr]

end

/-! ## SHAKE256 -/

open Standards in
theorem shake256_eq (m : List (BitVec 8)) (n : Nat) :
    shake256 m n = (bytesOfBitsLsb (Fips202.SHAKE256 (bitsOfBytesLsb m) (8 * n))).toList :=
  (sponge_eq m (r := 136) (by decide) (by decide) ..).trans
    (Frodo.sponge_eq (by decide) (by decide) m n)

end FrodoAsm.Verus.Kem
