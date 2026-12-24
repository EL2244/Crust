import Rust.Proof.Math.Defs

/-! Facts on words, bit by bit. -/

namespace FrodoAsm.Verus.Kem

/-- Proves an equation of words of 64 bits or fewer at each bit. -/
macro "bit_ext" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp))

theorem and_mask_toNat {w : Nat} (x : BitVec w) (k : Nat) (m : BitVec w) (h : m.toNat = 2 ^ k - 1) :
    (x &&& m).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

theorem and1_64 (x : u64) : (x &&& 1#64).toNat = x.toNat % 2 := and_mask_toNat x 1 _ rfl
theorem and8_64 (x : u64) : (x &&& 0xff#64).toNat = x.toNat % 256 := and_mask_toNat x 8 _ rfl
theorem and15_64 (x : u64) : (x &&& 0x7fff#64).toNat = x.toNat % 32768 := and_mask_toNat x 15 _ rfl
theorem and16_64 (x : u64) : (x &&& 0xffff#64).toNat = x.toNat % 65536 := and_mask_toNat x 16 _ rfl
theorem and1_32 (x : u32) : (x &&& 1#32).toNat = x.toNat % 2 := and_mask_toNat x 1 _ rfl
theorem and8_32 (x : u32) : (x &&& 0xff#32).toNat = x.toNat % 256 := and_mask_toNat x 8 _ rfl
theorem shr_toNat {w : Nat} (x : BitVec w) (k : Nat) : (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem or_byte (x : u64) (b : u8) (k : Nat) (hk : k ≤ 56) (hx : x.toNat < 2 ^ k) :
    (x ||| b.setWidth 64 <<< k).toNat = x.toNat + 2 ^ k * b.toNat := by
  have hb := b.isLt
  have h1 : 2 ^ k * b.toNat < 2 ^ 64 :=
    calc 2 ^ k * b.toNat < 2 ^ k * 2 ^ 8 := Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos k)
      _ ≤ 2 ^ 64 := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h1, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]

theorem or8_bytes (b0 b1 b2 b3 b4 b5 b6 b7 : u8) :
    (b0.setWidth 64 ||| b1.setWidth 64 <<< 8 ||| b2.setWidth 64 <<< 16 ||| b3.setWidth 64 <<< 24 |||
      b4.setWidth 64 <<< 32 ||| b5.setWidth 64 <<< 40 ||| b6.setWidth 64 <<< 48 ||| b7.setWidth 64 <<< 56).toNat =
    b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat + 4294967296 * b4.toNat +
      1099511627776 * b5.toNat + 281474976710656 * b6.toNat + 72057594037927936 * b7.toNat := by
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  have := b4.isLt; have := b5.isLt; have := b6.isLt; have := b7.isLt
  have h0 : (b0.setWidth 64).toNat = b0.toNat := by rw [BitVec.toNat_setWidth]; omega
  have h1 := or_byte _ b1 8 (by decide) (by rw [h0]; omega)
  have h2 := or_byte _ b2 16 (by decide) (by rw [h1, h0]; omega)
  have h3 := or_byte _ b3 24 (by decide) (by rw [h2, h1, h0]; omega)
  have h4 := or_byte _ b4 32 (by decide) (by rw [h3, h2, h1, h0]; omega)
  have h5 := or_byte _ b5 40 (by decide) (by rw [h4, h3, h2, h1, h0]; omega)
  have h6 := or_byte _ b6 48 (by decide) (by rw [h5, h4, h3, h2, h1, h0]; omega)
  have h7 := or_byte _ b7 56 (by decide) (by rw [h6, h5, h4, h3, h2, h1, h0]; omega)
  rw [h7, h6, h5, h4, h3, h2, h1, h0]; omega

theorem shr_and1 {w : Nat} (x : BitVec (w + 1)) (k : Nat) :
    x >>> k &&& 1#(w + 1) = (BitVec.ofBool (x.getLsbD k)).setWidth (w + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases i with _ | i <;> simp [BitVec.getLsbD_one]

theorem shr_and1_eq {w : Nat} {x y : BitVec (w + 1)} {k j : Nat} (h : x.getLsbD k = y.getLsbD j) :
    x >>> k &&& 1#(w + 1) = y >>> j &&& 1#(w + 1) := by rw [shr_and1, shr_and1, h]

theorem getLsbD_of_lt {w : Nat} (x : BitVec w) {n k : Nat} (h : x.toNat < 2 ^ n) (hk : n ≤ k) :
    x.getLsbD k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hk))

theorem mask_bit {w : Nat} (m : BitVec w) (n : Nat) (h : m.toNat = 2 ^ n - 1) (j : Nat) :
    m.getLsbD j = decide (j < n) := by
  rw [BitVec.getLsbD, h, Nat.testBit_two_pow_sub_one]

theorem and_mask_eq {w : Nat} {x y : BitVec w} (m : BitVec w) (n : Nat) (hm : m.toNat = 2 ^ n - 1)
    (h : ∀ i < n, x.getLsbD i = y.getLsbD i) : x &&& m = y &&& m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, mask_bit m n hm]
  by_cases hi : i < n
  · rw [h i hi]
  · simp [hi]

/-- Proves an equation of the low `n` bits of two words at each bit. -/
macro "low_bits " n:num : tactic => `(tactic| (
  refine and_mask_eq _ $n rfl fun i hi => ?_
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp))

theorem toNat_eq_zero {w : Nat} (x : BitVec w) : x.toNat = 0 ↔ x = 0#w :=
  ⟨fun h => BitVec.eq_of_toNat_eq (by simpa using h), fun h => by simp [h]⟩

variable [Unspecified]

theorem pow_two_eq (n : Nat) : pow 2 n = 2 ^ n := by
  induction n with
  | zero => rw [pow]; rfl
  | succ n ih => rw [pow, if_neg (by omega)]; simp [ih, Int.pow_succ, Int.mul_comm]

theorem pow2_eq (n : Nat) : pow2 n = 2 ^ n := by
  have : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := by push_cast; rfl
  rw [pow2, pow_two_eq, this, asNat_natCast]

theorem bit_eq (x k : Int) (h : 0 ≤ k) : bit x k = x / 2 ^ k.toNat % 2 := by
  rw [bit, asNat_of_nonneg h, pow2_eq, div_ne (by positivity)]; push_cast; rfl

theorem le64_toNat (m : Seq u8) (a : Int) :
    (le64_at m a).toNat = (Seq.index m a).toNat + 256 * (Seq.index m (a + 1)).toNat +
      65536 * (Seq.index m (a + 2)).toNat + 16777216 * (Seq.index m (a + 3)).toNat +
      4294967296 * (Seq.index m (a + 4)).toNat + 1099511627776 * (Seq.index m (a + 5)).toNat +
      281474976710656 * (Seq.index m (a + 6)).toNat + 72057594037927936 * (Seq.index m (a + 7)).toNat := by
  simp only [le64_at, asU64_u8]; exact or8_bytes ..

theorem be64_toNat (m : Seq u8) (a : Int) :
    (be64_at m a).toNat = (Seq.index m (a + 7)).toNat + 256 * (Seq.index m (a + 6)).toNat +
      65536 * (Seq.index m (a + 5)).toNat + 16777216 * (Seq.index m (a + 4)).toNat +
      4294967296 * (Seq.index m (a + 3)).toNat + 1099511627776 * (Seq.index m (a + 2)).toNat +
      281474976710656 * (Seq.index m (a + 1)).toNat + 72057594037927936 * (Seq.index m a).toNat := by
  have e (a b c d e f g h : u64) :
      a ||| b ||| c ||| d ||| e ||| f ||| g ||| h = h ||| g ||| f ||| e ||| d ||| c ||| b ||| a := by ac_rfl
  simp only [be64_at, asU64_u8]; rw [e]; exact or8_bytes ..

theorem asU64_toNat' (x : Int) (n : Nat) (h : x = n) (hn : n < 2 ^ 64) : (asU 64 x).toNat = n := by
  have := asU64_toNat x (by omega) (by omega); omega

theorem asU8_of_toNat (x : u8) : asU 8 (x.toNat : Int) = x := by
  rw [asU_toNat_eq _ _ x.isLt]; simp

theorem params_facts (set : ParamSet) : (params set).n_hat = 8 ∧ (params set).len_a = 128 ∧
    (set.level = .N640 ∧ (params set).log_q = 15 ∧ (params set).n = 640 ∧ (params set).b = 2 ∧ (params set).d = 12 ∧
      (params set).len_sec = 128 ∧ q (params set) = 32768 ∧ pow2 (params set).b = 4 ∨
    set.level = .N976 ∧ (params set).log_q = 16 ∧ (params set).n = 976 ∧ (params set).b = 3 ∧ (params set).d = 10 ∧
      (params set).len_sec = 192 ∧ q (params set) = 65536 ∧ pow2 (params set).b = 8 ∨
    set.level = .N1344 ∧ (params set).log_q = 16 ∧ (params set).n = 1344 ∧ (params set).b = 4 ∧ (params set).d = 6 ∧
      (params set).len_sec = 256 ∧ q (params set) = 65536 ∧ pow2 (params set).b = 16) := by
  obtain ⟨l, g, e⟩ := set
  cases l <;> simp [params, column, q, pow2_eq]

theorem q_cases (set : ParamSet) : q (params set) = 32768 ∨ q (params set) = 65536 := by
  have := params_facts set; omega
theorem q_pos (set : ParamSet) : 0 < q (params set) := by have := q_cases set; omega
theorem n_pos (set : ParamSet) : 0 < (params set).n := by have := params_facts set; omega
theorem word_bound (m : Seq u8) (i : Int) : 0 ≤ word m i ∧ word m i < 65536 := by
  have := (Seq.index m (2 * i)).isLt; have := (Seq.index m (2 * i + 1)).isLt
  unfold word; omega

theorem index_matrix (n1 n2 : Nat) (f : Int → Int → Int) {i j : Int} (hi : 0 ≤ i ∧ i < n1) (hj : 0 ≤ j ∧ j < n2) :
    Seq.index (Seq.index (matrix n1 n2 f) i) j = f i j := by
  rw [matrix, Seq.index_new _ _ hi.1 hi.2, Seq.index_new _ _ hj.1 hj.2]

theorem shaped_matrix (n1 n2 : Nat) (f : Int → Int → Int) : shaped (matrix n1 n2 f) n1 n2 :=
  ⟨Seq.len_new .., fun i hi => by rw [matrix, Seq.index_new _ _ hi.1 hi.2, Seq.len_new]⟩

/-- A bound on the parameters or on a word. -/
macro "bound_fact" : tactic => `(tactic| first
  | exact q_cases _ | exact q_pos _ | exact n_pos _ | exact word_bound _ _)

end FrodoAsm.Verus.Kem
