import Forms.Aes
import Proof.Frodo.Words
import Proof.Model.Memory
import Proof.Standards.AesRound
import Proof.Model.X86.Aes

/-!
# The matrix from AES-128, by blocks, without its first two rounds

`aes_block rk i j` is the block of eight entries of row `i` from column `j`, and `aes_state k x n`
is the state after round `n` under the round keys `k`.

The input `i || j || 0` is column 0 of the state. After round 1 columns 0 and 3 depend on `i` alone
and columns 1 and 2 on `j` alone, so after the substitution of round 2 each byte depends on one of
the two, and the rest of round 2 is linear. So the state after round 2 is a sum of a block of `i`,
a block of `j` and a fixed block (`aes_state_skip`). `aes_tail_aesenc` and `aes_tail_aese` give the
other eight rounds as the instructions of the two architectures.
-/

namespace FrodoAsm.Frodo

open Fips197 hiding word

/-! ## The linear transformations -/

theorem SHIFTROWS_xor (x y : BitVec 128) : SHIFTROWS (x ^^^ y) = SHIFTROWS x ^^^ SHIFTROWS y :=
  block_ext fun i hi => by simp only [byte_xor, byte_SHIFTROWS _ hi]

theorem MIXCOLUMNS_xor (x y : BitVec 128) : MIXCOLUMNS (x ^^^ y) = MIXCOLUMNS x ^^^ MIXCOLUMNS y :=
  block_ext fun i hi => by
    simp only [byte_xor, byte_MIXCOLUMNS _ hi, mul_xor_right]
    ac_rfl

/-! ## Rounds over a function of round keys -/

/-- A round without its round key. -/
def aes_mix (s : BitVec 128) : BitVec 128 := MIXCOLUMNS (SHIFTROWS (SUBBYTES s))

/-- The state after round `n` on the block `x`, round key `r` being `k r`. -/
def aes_state (k : Nat → BitVec 128) (x : BitVec 128) : Nat → BitVec 128
  | 0 => x ^^^ k 0
  | n + 1 => aes_mix (aes_state k x n) ^^^ k (n + 1)

/-- Rounds 3 to 10 on the state `s` after round 2. -/
def aes_tail (k : Nat → BitVec 128) (s : BitVec 128) : BitVec 128 :=
  SHIFTROWS (SUBBYTES (aes_mix (aes_mix (aes_mix (aes_mix (aes_mix (aes_mix (aes_mix s ^^^ k 3) ^^^
    k 4) ^^^ k 5) ^^^ k 6) ^^^ k 7) ^^^ k 8) ^^^ k 9)) ^^^ k 10

/-- `AESENC` is a round. -/
theorem aesenc_eq (s k : BitVec 128) : X86.aesenc s k = aes_mix s ^^^ k := rfl

/-- `AESENCLAST` is the last round. -/
theorem aesenclast_eq (s k : BitVec 128) : X86.aesenclast s k = SHIFTROWS (SUBBYTES s) ^^^ k :=
  rfl

/-- `AESE` and `AESMC` are a round of the sum of the operands, without its round key. -/
theorem aesmc_aese (d n : BitVec 128) : aesmc (aese d n) = aes_mix (d ^^^ n) := aesmc_aese_eq d n

/-- A byte of a round reads four bytes of the state, one of each row. -/
theorem byte_aes_mix_congr {s t : BitVec 128} {i : Nat} (hi : i < 16)
    (h : ∀ r, r < 4 → byte s (r + 4 * ((i / 4 + r) % 4)) = byte t (r + 4 * ((i / 4 + r) % 4))) :
    byte (aes_mix s) i = byte (aes_mix t) i := by
  have hrow : ∀ r, r < 4 → byte (SHIFTROWS (SUBBYTES s)) (r + 4 * (i / 4)) =
      byte (SHIFTROWS (SUBBYTES t)) (r + 4 * (i / 4)) := by
    intro r hr
    have hm : (r + 4 * (i / 4)) % 4 = r := by omega
    have hd : (r + 4 * (i / 4)) / 4 = i / 4 := by omega
    rw [byte_SHIFTROWS _ (by omega), byte_SHIFTROWS _ (by omega), byte_SUBBYTES _ (by omega),
      byte_SUBBYTES _ (by omega), hm, hd, h r hr]
  rw [aes_mix, aes_mix, byte_MIXCOLUMNS _ hi, byte_MIXCOLUMNS _ hi, hrow _ (by omega),
    hrow _ (by omega), hrow _ (by omega), hrow _ (by omega)]

/-! ## The round keys, the input and the block -/

/-- Round key `r` of a key schedule of bytes. -/
def rkey (rk : List (BitVec 8)) (r : Nat) : BitVec 128 := block_of (rk.drop (16 * r))

/-- The input of the block of row `i` from column `j`. -/
def inblock (i j : Nat) : BitVec 128 := block_of (aes_input i j)

/-- The block of row `i` from column `j`. -/
def aes_block (rk : List (BitVec 8)) (i j : Nat) : BitVec 128 :=
  CIPHER (inblock i j) 10 (words_of rk 44)

/-- The entry of row `i` and column `j` as a word: a field of its block. -/
def aes_entry16 (rk : List (BitVec 8)) (i j : Nat) : BitVec 16 :=
  (aes_block rk i (j - j % 8)).extractLsb' (16 * (j % 8)) 16

theorem byte_rkey (rk : List (BitVec 8)) (r : Nat) {i : Nat} (hi : i < 16) :
    byte (rkey rk r) i = nth (16 * r + i) rk := by
  simp only [rkey, block_of, byte_block _ hi, nth, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A round key of a key schedule in memory is the read of its sixteen bytes. -/
theorem rkey_read (a : BitVec 64) (m : Memory) {r : Nat} (hr : r ≤ 10) :
    rkey (load_list a 176 m) r =
      load128 (a + BitVec.ofNat 64 (16 * r)) m := by
  refine block_ext fun q hq => ?_
  have hlt : 16 * r + q < 176 := by omega
  have hin := load_nat_of_inside (a + BitVec.ofNat 64 (16 * r)) q 1 16 m (by omega)
  rw [load_nat_succ, load_nat_zero, Arm.add_ofNat_add_ofNat, Arm.add_ofNat_add_ofNat] at hin
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.add_zero] at hin
  rw [byte_rkey _ _ hq, load_list_range]
  simp only [nth, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
    Option.map_some, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  rw [hin, load128_def, byte, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (load_nat_lt _ 16 m), Nat.shiftRight_eq_div_pow]

/-- The round keys of the words of a key schedule of bytes. -/
theorem round_key_words_of (rk : List (BitVec 8)) {r : Nat} (hr : r ≤ 10) :
    round_key (words_of rk 44) r = rkey rk r := by
  have hw : ∀ q, q < 44 → (words_of rk 44).getD q 0 = Fips197.word fun k => nth (4 * q + k) rk := by
    intro q hq
    simp [words_of, hq]
  have he : ∀ c k, 4 * (4 * r + c) + k = 16 * r + (4 * c + k) := by omega
  have he0 : ∀ k, 4 * (4 * r) + k = 16 * r + k := by omega
  have hk : rkey rk r = block fun i => nth (16 * r + i) rk :=
    block_ext fun i hi => by rw [byte_rkey _ _ hi, byte_block _ hi]
  rw [round_key, hw _ (by omega), hw _ (by omega), hw _ (by omega), hw _ (by omega), hk]
  simp only [he, he0, Fips197.word, block, Nat.reduceMul, Nat.reduceAdd]
  apply BitVec.eq_of_toNat_eq
  repeat rw [BitVec.toNat_append]
  simp only [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.or_assoc, Nat.reduceAdd]

/-! ## The cipher is that of note 000014 -/

section
open Standards.Fips197 (Additive.ext₂ forall_byte)
open Agree.Aes (subShift mix Numbers)

private theorem mul_eq (b c : BitVec 8) : mul b c = Standards.Fips197.mul b c := by
  refine Additive.ext₂ mul Standards.Fips197.mul (fun _ _ _ => mul_xor_left ..)
    (fun _ _ _ => Standards.Fips197.xor_mul ..) (fun _ _ _ => mul_xor_right ..)
    Standards.Fips197.mul_xor ?_ b c
  simp only [Standards.Fips197.mul_eq_multiple]; decide +kernel

theorem SBOX_eq (b : BitVec 8) : SBOX b = Standards.Fips197.SBOX b := by
  have p (n) : pow b n = Standards.Fips197.pow b n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow, mul_eq, ih, Standards.Fips197.pow]
  rw [SBOX, inverse, p, Standards.Fips197.pow_254, Standards.Fips197.SBOX_eq]
  clear p; revert b; exact forall_byte (by decide +kernel)

private theorem sub_eq (s : BitVec 128) {i : Nat} (hi : i < 16) :
    byte (SHIFTROWS (SUBBYTES s)) i = subShift (byte s) i := by
  rw [byte_SHIFTROWS _ hi, byte_SUBBYTES _ (by omega), SBOX_eq, subShift]
  congr 2; omega

private theorem round_eq (s : BitVec 128) {i : Nat} (hi : i < 16) :
    byte (MIXCOLUMNS (SHIFTROWS (SUBBYTES s))) i = mix (subShift (byte s)) i := by
  rw [byte_MIXCOLUMNS _ hi, mul_eq, mul_eq, sub_eq _ (by omega), sub_eq _ (by omega),
    sub_eq _ (by omega), sub_eq _ (by omega), mix]
  simp only [Nat.add_zero, Nat.add_comm (i / 4 * 4), Nat.mul_comm 4]

private theorem key_eq (rk : List (BitVec 8)) (s : BitVec 128) {r i : Nat} (hr : r ≤ 10)
    (hi : i < 16) :
    byte (ADDROUNDKEY s (round_key (words_of rk 44) r)) i = byte s i ^^^ nth (16 * r + i) rk := by
  rw [ADDROUNDKEY, byte_xor, round_key_words_of rk hr, byte_rkey _ _ hi]

private theorem numbers (rk : List (BitVec 8)) : Numbers (nth · rk) (as_schedule rk) :=
  fun _ _ _ _ => by simp [as_schedule]

theorem cipher_eq (inp rk : List (BitVec 8)) : cipher inp rk =
    (List.range 16).map (byte (CIPHER (block_of inp) 10 (words_of rk 44))) := by
  rw [cipher]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi : i < 16 := by simpa using hi
  rw [Vector.getElem_toList, Agree.Aes.getElem_CIPHER _ (numbers rk)
    (fun n => byte (CIPHER_rounds (words_of rk 44) (block_of inp) n)) (fun i h => ?_)
    (fun r _ i h => ?_) i hi, List.getElem_map, List.getElem_range, CIPHER,
    key_eq _ _ (by decide) hi, sub_eq _ hi]
  · rw [CIPHER_rounds, key_eq _ _ (by decide) h, block_of, byte_block _ h]; simp [as_block]
  · rw [CIPHER_rounds, key_eq _ _ (by omega) h, round_eq _ h]

theorem getElem_two_rounds (rk b : List (BitVec 8)) {i : Nat} (hi : i < 16) :
    (two_rounds rk b)[i] = byte (two_rounds128 rk b) i := by
  have x : Standards.Fips197.toState (as_block b) = Agree.Aes.state (nth · b) := by
    simp [Standards.Fips197.toState, Agree.Aes.state, as_block]
  have s {f g : Nat → BitVec 8} (h : ∀ i < 16, f i = g i) {i} :
      mix (subShift f) i = mix (subShift g) i := by
    simp only [mix, subShift, h _ (Nat.mod_lt _ (by decide))]
  simp only [two_rounds, x, Agree.Aes.add_eq (numbers rk) _ 0, Agree.Aes.add_eq (numbers rk) _ 1,
    Agree.Aes.subShift_eq, Agree.Aes.mix_eq]
  rw [two_rounds128, round_eq _ hi]
  simp only [Standards.Fips197.toBlock, Agree.Aes.state, Vector.getElem_ofFn,
    Standards.Fips197.get_array, Nat.mod_add_div]
  refine s fun i h => ?_
  rw [CIPHER_rounds, key_eq _ _ (by decide) h, round_eq _ h]
  refine congrArg (· ^^^ _) (s fun i h => ?_)
  rw [CIPHER_rounds, key_eq _ _ (by decide) h, block_of, byte_block _ h]

theorem index_term_words (rk : List (BitVec 8)) (by_column : Bool) (i : Nat) :
    index_term rk by_column i = (List.range 16).map (byte (ADDROUNDKEY
      (two_rounds128 rk (if by_column then aes_input 0 i else aes_input i 0))
      (two_rounds128 rk (aes_input 0 0)))) := by
  refine List.ext_getElem (by simp [index_term]) fun j hj _ => ?_
  have hj : j < 16 := by simpa [index_term] using hj
  simp [index_term, getElem_two_rounds _ _ hj, ADDROUNDKEY, byte_xor]

end

theorem inblock_eq {i j : Nat} (hi : i < 65536) (hj : j < 65536) :
    inblock i j = BitVec.ofNat 128 (i + 65536 * j) := by
  refine block_ext fun q hq => ?_
  rw [inblock, block_of, byte_block _ hq]
  apply BitVec.eq_of_toNat_eq
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨
      q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;>
    simp [aes_input, byte, nth, Nat.shiftRight_eq_div_pow] <;> omega

/-- The rounds of `CIPHER` on the words of a key schedule of bytes. -/
theorem CIPHER_rounds_eq (rk : List (BitVec 8)) (x : BitVec 128) {n : Nat} (hn : n ≤ 10) :
    CIPHER_rounds (words_of rk 44) x n = aes_state (rkey rk) x n := by
  induction n with
  | zero => rw [CIPHER_rounds, round_key_words_of rk hn, aes_state, ADDROUNDKEY]
  | succ n ih =>
    rw [CIPHER_rounds, round_key_words_of rk hn, ih (by omega), aes_state, ADDROUNDKEY, aes_mix]

/-- A block is rounds 3 to 10 on the state after round 2. -/
theorem aes_block_eq (rk : List (BitVec 8)) (i j : Nat) :
    aes_block rk i j = aes_tail (rkey rk) (aes_state (rkey rk) (inblock i j) 2) := by
  rw [aes_block, CIPHER, CIPHER_rounds_eq rk _ (by decide), round_key_words_of rk (by decide),
    ADDROUNDKEY, aes_tail]
  simp only [Nat.reduceSub, aes_state, Nat.reduceAdd]

/-- An entry of the matrix, as a word, is a field of its block. -/
theorem ofInt_aes_entry (rk : List (BitVec 8)) (i j : Nat) :
    BitVec.ofInt 16 (aes_entry rk i j) = aes_entry16 rk i j := by
  have hb : ∀ (x : BitVec 128) (q : Nat), q < 16 →
      nth q ((List.range 16).map (byte x)) = byte x q := by
    intro x q hq
    simp only [nth, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq,
      Option.map_some, Option.getD_some]
  have he : 8 * (2 * (j % 8)) = 16 * (j % 8) := by omega
  rw [aes_entry, ofInt_word, w16, cipher_eq, hb _ _ (by omega), hb _ _ (by omega), byte, byte,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega), he]
  rfl

/-- Entry `t` of the block at column `8 * b`. -/
theorem aes_entry16_block (rk : List (BitVec 8)) (i b : Nat) {t : Nat} (ht : t < 8) :
    aes_entry16 rk i (8 * b + t) = (aes_block rk i (8 * b)).extractLsb' (16 * t) 16 := by
  have hm : (8 * b + t) % 8 = t := by omega
  rw [aes_entry16, hm, Nat.add_sub_cancel]

/-! ## The first two rounds -/

/-- The bytes of the input other than 2 and 3 do not depend on the column. -/
theorem byte_inblock_row (i j j' : Nat) {q : Nat} (hq : q < 16) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    byte (inblock i j) q = byte (inblock i j') q := by
  rw [inblock, inblock, block_of, block_of, byte_block _ hq, byte_block _ hq]
  match q, h2, h3 with
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | q + 4, _, _ => rfl

/-- The bytes of the input other than 0 and 1 do not depend on the row. -/
theorem byte_inblock_col (i i' j : Nat) {q : Nat} (hq : q < 16) (h0 : q ≠ 0) (h1 : q ≠ 1) :
    byte (inblock i j) q = byte (inblock i' j) q := by
  rw [inblock, inblock, block_of, block_of, byte_block _ hq, byte_block _ hq]
  match q, h0, h1 with
  | q + 2, _, _ => rfl

/-- Columns 0 and 3 of the state after round 1 do not depend on the column of the matrix. -/
theorem byte_state_one_row (k : Nat → BitVec 128) (i j j' : Nat) {p : Nat} (hp : p < 16)
    (hc : p < 4 ∨ 12 ≤ p) :
    byte (aes_state k (inblock i j) 1) p = byte (aes_state k (inblock i j') 1) p := by
  rw [aes_state, aes_state, aes_state, aes_state, byte_xor, byte_xor,
    byte_aes_mix_congr hp fun r hr => ?_]
  rw [byte_xor, byte_xor, byte_inblock_row i j j' (by omega) (by omega) (by omega)]

/-- Columns 1 and 2 of the state after round 1 do not depend on the row of the matrix. -/
theorem byte_state_one_col (k : Nat → BitVec 128) (i i' j : Nat) {p : Nat} (h4 : 4 ≤ p)
    (h12 : p < 12) :
    byte (aes_state k (inblock i j) 1) p = byte (aes_state k (inblock i' j) 1) p := by
  rw [aes_state, aes_state, aes_state, aes_state, byte_xor, byte_xor,
    byte_aes_mix_congr (by omega) fun r hr => ?_]
  rw [byte_xor, byte_xor, byte_inblock_col i i' j (by omega) (by omega) (by omega)]

/-- Round 2 before its round key: a sum of those at `(i, j0)`, `(i0, j)` and `(i0, j0)`. -/
theorem aes_mix_skip (k : Nat → BitVec 128) (i j i0 j0 : Nat) :
    aes_mix (aes_state k (inblock i j) 1) =
      aes_mix (aes_state k (inblock i j0) 1) ^^^ aes_mix (aes_state k (inblock i0 j) 1) ^^^
        aes_mix (aes_state k (inblock i0 j0) 1) := by
  simp only [aes_mix, ← MIXCOLUMNS_xor, ← SHIFTROWS_xor]
  refine congrArg _ (congrArg _ (block_ext fun p hp => ?_))
  simp only [byte_xor, byte_SUBBYTES _ hp]
  by_cases hc : p < 4 ∨ 12 ≤ p
  · -- A byte of the row: the last two terms cancel.
    rw [byte_state_one_row k i j j0 hp hc, byte_state_one_row k i0 j j0 hp hc, xor_xor_cancel]
  · -- A byte of the column: the first and the last term cancel.
    rw [byte_state_one_col k i i0 j (by omega) (by omega),
      byte_state_one_col k i i0 j0 (by omega) (by omega), BitVec.xor_comm (SBOX _) (SBOX _),
      xor_xor_cancel]

/-- The state after round 2 is the sum of those at `(i, j0)`, `(i0, j)` and `(i0, j0)`. -/
theorem aes_state_skip (k : Nat → BitVec 128) (i j i0 j0 : Nat) :
    aes_state k (inblock i j) 2 =
      aes_state k (inblock i j0) 2 ^^^ aes_state k (inblock i0 j) 2 ^^^
        aes_state k (inblock i0 j0) 2 := by
  have h : ∀ a b c x : BitVec 128, a ^^^ b ^^^ c ^^^ x = (a ^^^ x) ^^^ (b ^^^ x) ^^^ (c ^^^ x) := by
    intro a b c x
    have : (a ^^^ x) ^^^ (b ^^^ x) ^^^ (c ^^^ x) = a ^^^ b ^^^ c ^^^ x ^^^ (x ^^^ x) := by ac_rfl
    rw [this, BitVec.xor_self, BitVec.xor_zero]
  rw [aes_state, aes_mix_skip k i j i0 j0]
  exact h _ _ _ _

/-! ## As the instructions of x86-64 -/

/-- The state after round 2: a sum and two `AESENC`. -/
theorem aes_state_two_aesenc (k : Nat → BitVec 128) (x : BitVec 128) :
    aes_state k x 2 = X86.aesenc (X86.aesenc (x ^^^ k 0) (k 1)) (k 2) := by
  simp only [aesenc_eq, aes_state, Nat.reduceAdd]

/-- Rounds 3 to 10: seven `AESENC` and `AESENCLAST`. -/
theorem aes_tail_aesenc (k : Nat → BitVec 128) (s : BitVec 128) :
    aes_tail k s =
      X86.aesenclast (X86.aesenc (X86.aesenc (X86.aesenc (X86.aesenc (X86.aesenc (X86.aesenc
        (X86.aesenc s (k 3)) (k 4)) (k 5)) (k 6)) (k 7)) (k 8)) (k 9)) (k 10) := by
  simp only [aesenc_eq, aesenclast_eq, aes_tail]

theorem aesenc_xor_key (s k c : BitVec 128) : X86.aesenc s (k ^^^ c) = X86.aesenc s k ^^^ c := by
  rw [aesenc_eq, aesenc_eq, BitVec.xor_assoc]

/-- The block of row `i` that the x86-64 routines compute: the state after round 2 at column 0. -/
def aes_F (k : Nat → BitVec 128) (i : Nat) : BitVec 128 :=
  X86.aesenc (X86.aesenc (BitVec.ofNat 128 i ^^^ k 0) (k 1)) (k 2)

/-- The block of column `j`: the state after round 2 at row 0, with `aes_F k 0` added. -/
def aes_G (k : Nat → BitVec 128) (j : Nat) : BitVec 128 :=
  X86.aesenc (X86.aesenc (BitVec.ofNat 128 (65536 * j) ^^^ k 0) (k 1)) (k 2 ^^^ aes_F k 0)

/-- The state after round 2 is the sum of the block of the row and the block of the column. -/
theorem aes_F_xor_G (k : Nat → BitVec 128) {i j : Nat} (hi : i < 65536) (hj : j < 65536) :
    aes_F k i ^^^ aes_G k j = aes_state k (inblock i j) 2 := by
  rw [aes_state_skip k i j 0 0, inblock_eq hi (by decide), inblock_eq (by decide) hj,
    inblock_eq (by decide) (by decide), aes_G, aesenc_xor_key, aes_F, aes_F, BitVec.xor_assoc]
  simp only [aes_state_two_aesenc, Nat.mul_zero, Nat.add_zero, Nat.zero_add]

/-- Rounds 3 to 10 on that sum, under round keys `k` that are those of `rk`, are the block. -/
theorem aes_tail_F_G (rk : List (BitVec 8)) {k : Nat → BitVec 128}
    (hk : ∀ r, r ≤ 10 → k r = rkey rk r) {i j : Nat} (hi : i < 65536) (hj : j < 65536) :
    aes_tail k (aes_F k i ^^^ aes_G k j) = aes_block rk i j := by
  rw [aes_block_eq, aes_F_xor_G k hi hj]
  simp only [aes_tail, aes_state, Nat.reduceAdd, hk, Nat.reduceLeDiff, Nat.zero_le, Nat.le_refl]

/-! ## As the instructions of aarch64 -/

/-- Two pairs `AESE; AESMC` with round keys 0 and 1: round 2 before its round key. -/
def aes_pre (k : Nat → BitVec 128) (x : BitVec 128) : BitVec 128 :=
  aesmc (aese (aesmc (aese x (k 0))) (k 1))

/-- The state after round 2 is two pairs and round key 2. -/
theorem aes_state_two_aese (k : Nat → BitVec 128) (x : BitVec 128) :
    aes_state k x 2 = aes_pre k x ^^^ k 2 := by
  simp only [aes_pre, aesmc_aese, aes_state, Nat.reduceAdd]

/-- The two pairs at `(i, j)` are the sum of those at `(i, j0)`, `(i0, j)` and `(i0, j0)`. -/
theorem aes_pre_skip (k : Nat → BitVec 128) (i j i0 j0 : Nat) :
    aes_pre k (inblock i j) =
      aes_pre k (inblock i j0) ^^^ aes_pre k (inblock i0 j) ^^^ aes_pre k (inblock i0 j0) := by
  simp only [aes_pre, aesmc_aese]
  exact aes_mix_skip k i j i0 j0

/-- Rounds 3 to 10 on `f ^^^ g`: seven pairs, the first on `f` and `g`, a last `AESE`, and round
key 10. -/
theorem aes_tail_aese (k : Nat → BitVec 128) (f g : BitVec 128) :
    aes_tail k (f ^^^ g) =
      aese (aesmc (aese (aesmc (aese (aesmc (aese (aesmc (aese (aesmc (aese (aesmc (aese
        (aesmc (aese f g)) (k 3))) (k 4))) (k 5))) (k 6))) (k 7))) (k 8))) (k 9) ^^^ k 10 := by
  simp only [aesmc_aese, aes_tail]
  rw [aese_eq, ADDROUNDKEY]

/-- The same under round keys `k` that are those of `rk`, with the inputs as numbers and
`(i0, j0) = (0, 0)`: rounds 3 to 10 on `f ^^^ g` (`aes_tail_aese`) are the block. -/
theorem aes_tail_pre (rk : List (BitVec 8)) {k : Nat → BitVec 128}
    (hk : ∀ r, r ≤ 10 → k r = rkey rk r) {i j : Nat} (hi : i < 65536) (hj : j < 65536)
    {f g : BitVec 128}
    (h : f ^^^ g = aes_pre k (BitVec.ofNat 128 i) ^^^ aes_pre k (BitVec.ofNat 128 (65536 * j)) ^^^
      aes_pre k 0#128 ^^^ k 2) :
    aes_tail k (f ^^^ g) = aes_block rk i j := by
  rw [← aes_tail_F_G rk hk hi hj, aes_F_xor_G k hi hj, aes_state_two_aese, aes_pre_skip k i j 0 0,
    inblock_eq hi (by decide), inblock_eq (by decide) hj, inblock_eq (by decide) (by decide), h]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]

end FrodoAsm.Frodo
