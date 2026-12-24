import Proof.Verus.Basic
import Proof.Frodo.Aes
import Proof.Frodo.Sponge

/-! # AES of the Verus specification is that of note 000014 -/

namespace FrodoAsm.Verus

open Fips197 hiding word round_key affine

/-! ## Bytes -/

theorem xtimes_eq : ∀ b, xtimes b = XTIMES b := forall_bv8 (by decide +kernel)

theorem affine_eq : ∀ b, affine b = Fips197.affine b := forall_bv8 (by decide +kernel)

theorem term_eq (c p : BitVec 8) (i : Nat) (hi : i < 8) :
    term c (BitVec.ofNat 8 i) p = if c.getLsbD i then p else 0 := by
  have h : ∀ c : BitVec 8, ∀ i, i < 8 →
      (c >>> (BitVec.ofNat 8 i).toNat &&& 1#8 = 1#8 ↔ c.getLsbD i = true) :=
    forall_bv8 (by decide +kernel)
  simp only [term, h c i hi]
  rfl

theorem gf_mul_eq (b c : BitVec 8) : gf_mul b c = mul b c := by
  simp (disch := decide) only [gf_mul, product, sum8, xtimes_eq, term_eq, mul, mul_aux, XTIMES_pow,
    BitVec.xor_assoc]
  exact (BitVec.zero_xor).symm

variable [U : Unspecified]

theorem sbox_eq (b : BitVec 8) : sbox b = SBOX b := by
  rw [sbox, SBOX, affine_eq, gf_inv]
  by_cases h : b = 0
  · subst h; rfl
  · have hc := U.choose_spec (fun c => decide (is_inverse b c)) (inverse b)
      (decide_eq_true ((gf_mul_eq _ _).trans (mul_inverse b h)))
    rw [ite_eq_right h, ite_eq_right (show ¬b = 0#8 from h),
      inverse_unique b _ ((gf_mul_eq _ _).symm.trans (of_decide_eq_true hc))]
    rfl

/-! ## Blocks -/

/-- The sixteen bytes of a block. -/
def unblock (x : BitVec 128) : List (BitVec 8) := (List.range 16).map (byte x)

theorem index_unblock (x : BitVec 128) {k : Int} {i : Nat} (h : k = i) (hi : i < 16) :
    Seq.index (unblock x) k = byte x i := by
  rw [index_eq _ h (by simpa [unblock] using hi), unblock, Frodo.nth_map_range _ hi]

omit U in
theorem unblock_block_of {l : List (BitVec 8)} (h : l.length = 16) :
    unblock (Frodo.block_of l) = l :=
  Frodo.ext_nth (by simp [unblock, h]) fun i hi => by
    have hi : i < 16 := by simpa [unblock] using hi
    rw [unblock, Frodo.nth_map_range _ hi, Frodo.block_of, Frodo.byte_block _ hi]

theorem sub_bytes_eq (x : BitVec 128) : sub_bytes (unblock x) = unblock (SUBBYTES x) :=
  new_eq fun i hi => by rw [index_unblock x rfl hi, sbox_eq, Frodo.byte_SUBBYTES _ hi]

theorem shift_rows_eq (x : BitVec 128) : shift_rows (unblock x) = unblock (SHIFTROWS x) :=
  new_eq fun i hi => by
    rw [Frodo.byte_SHIFTROWS _ hi]
    exact index_unblock x (by omega) (by omega)

theorem mix_columns_eq (x : BitVec 128) : mix_columns (unblock x) = unblock (MIXCOLUMNS x) :=
  new_eq fun i hi => by
    have hb : ∀ r : Nat, r < 4 →
        Seq.index (unblock x) (4 * ((i : Int) / 4) + r) = state x r (i / 4) :=
      fun r hr => index_unblock x (by omega) (by omega)
    have h0 := hb 0 (by decide)
    rw [Int.natCast_zero, Int.add_zero] at h0
    show mix_column _ _ (Seq.index _ (_ + (1 : Nat))) (Seq.index _ (_ + (2 : Nat)))
      (Seq.index _ (_ + (3 : Nat))) = _
    rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), MIXCOLUMNS, of_state,
      Frodo.byte_block _ hi, show (i : Int) % 4 = (i % 4 : Nat) by omega]
    have h : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases h with h | h | h | h <;> simp [h, mix_column, gf_mul_eq]

theorem add_round_key_eq (x k : BitVec 128) :
    add_round_key (unblock x) (unblock k) = unblock (ADDROUNDKEY x k) :=
  new_eq fun i hi => by
    rw [index_unblock x rfl hi, index_unblock k rfl hi, ADDROUNDKEY, Frodo.byte_xor]

theorem round_key_eq {rk : List (BitVec 8)} (hk : rk.length = 176) {r : Nat} (hr : r ≤ 10) :
    round_key rk r = unblock (Fips197.round_key (Frodo.words_of rk 44) r) := by
  rw [round_key, subrange_eq rk (i := 16 * r) (j := 16 * r + 16) (by omega) (by omega) (by omega)
    (by omega), Frodo.round_key_words_of rk hr]
  have hl : (Frodo.subrange rk (16 * r) (16 * r + 16)).length = 16 := by
    simp only [Frodo.subrange, List.length_drop, List.length_take]; omega
  refine Frodo.ext_nth (by simp [hl, unblock]) fun i hi => ?_
  rw [hl] at hi
  rw [unblock, Frodo.nth_map_range _ hi, Frodo.byte_rkey _ _ hi, Frodo.subrange, Frodo.nth_drop,
    Frodo.nth_take _ (by omega)]

theorem rounds_eq {rk : List (BitVec 8)} (hk : rk.length = 176) (x : BitVec 128) {n : Nat}
    (hn : n ≤ 10) :
    rounds (unblock x) rk n = unblock (CIPHER_rounds (Frodo.words_of rk 44) x n) := by
  induction n with
  | zero => rw [rounds, ite_eq_left rfl, round_key_eq hk hn, add_round_key_eq, CIPHER_rounds]
  | succ n ih =>
    rw [rounds, ite_eq_right (by omega), asNat_eq (n := n) (by omega), ih (by omega), sub_bytes_eq,
      shift_rows_eq, mix_columns_eq, round_key_eq hk hn, add_round_key_eq, CIPHER_rounds]

theorem cipher_eq {inp rk : List (BitVec 8)} (hi : inp.length = 16) (hk : rk.length = 176) :
    cipher inp 10 rk = Frodo.cipher inp rk := by
  conv => lhs; rw [← unblock_block_of hi]
  rw [cipher, asNat_eq (n := 9) (by decide), rounds_eq hk _ (by decide), sub_bytes_eq,
    shift_rows_eq, round_key_eq hk (by decide), add_round_key_eq, Frodo.cipher_eq]
  rfl

/-! ## The matrix -/

theorem aes_input_eq {x y : Int} {i j : Nat} (hx : x = i) (hy : y = j) (hi : i < 65536)
    (hj : j < 65536) : aes_input x y = Frodo.aes_input i j := by
  rw [aes_input, asU_eq (x := x % 256) (n := i % 256) (by omega) (by omega),
    asU_eq (x := x / 256) (n := i / 256) (by omega) (by omega),
    asU_eq (x := y % 256) (n := j % 256) (by omega) (by omega),
    asU_eq (x := y / 256) (n := j / 256) (by omega) (by omega)]
  rfl

omit U in
theorem length_aes_input (i j : Nat) : (Frodo.aes_input i j).length = 16 := rfl

theorem aes_entry_eq {rk : List (BitVec 8)} (hk : rk.length = 176) {x y : Int} {i j : Nat}
    (hx : x = i) (hy : y = j) (hi : i < 65536) (hj : j < 65536) :
    aes_entry rk x y = Frodo.aes_entry rk i j := by
  rw [aes_entry, aes_input_eq (j := j - j % 8) hx (by omega) hi (by omega),
    cipher_eq (length_aes_input _ _) hk, Frodo.aes_entry]
  refine word_eq _ (by omega) ?_
  simp only [Frodo.cipher_eq, List.length_map, List.length_range]; omega

theorem two_rounds_eq {rk b : List (BitVec 8)} (hk : rk.length = 176) (hb : b.length = 16) :
    two_rounds rk b = unblock (Frodo.two_rounds128 rk b) := by
  conv => lhs; rw [← unblock_block_of hb]
  rw [two_rounds, rounds_eq hk _ (by decide), sub_bytes_eq, shift_rows_eq, mix_columns_eq]
  rfl

theorem index_term_eq {rk : List (BitVec 8)} (hk : rk.length = 176) (by_column : Bool) {i : Nat}
    (hi : i < 65536) : index_term rk by_column i = Frodo.index_term rk by_column i := by
  simp only [index_term, aes_input_eq (x := 0) (i := 0) (j := i) rfl rfl (by decide) hi,
    aes_input_eq (y := 0) (i := i) (j := 0) rfl rfl hi (by decide),
    aes_input_eq (x := 0) (y := 0) (i := 0) (j := 0) rfl rfl (by decide) (by decide)]
  rw [two_rounds_eq hk (by split <;> rfl), two_rounds_eq hk rfl, add_round_key_eq,
    Frodo.index_term_words]
  rfl

end FrodoAsm.Verus
