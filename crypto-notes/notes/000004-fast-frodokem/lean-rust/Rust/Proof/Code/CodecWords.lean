import Rust.Proof.Code.Params
import Rust.Proof.Code.Sha3
import Rust.Proof.Code.Lifts
import Rust.Proof.Math.Adding
import Rust.Proof.Math.Message
import Rust.Proof.Math.Packing
import Rust.Proof.Math.Support

/-! The functions of frodo::codec meet their Verus contracts. -/

set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified] [Outside] [Contracts]

theorem cast32_val (b : Std.Usize) (h : b.val ≤ 8) : (UScalar.cast .U32 b).val = b.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)

theorem cast8_bv (x : Std.U32) (h : x.val < 256) : (UScalar.cast .U8 x).bv = asU 8 (x.bv.toNat : Int) := by
  rw [asU_toNat_eq 8 x.bv h]; rfl

theorem asU32_eq (x : Std.U32) (n : Int) (h : n = x.val) : asU 32 n = x.bv := by
  subst h; rw [show x.val = x.bv.toNat from rfl, asU_toNat_eq 32 x.bv x.bv.isLt]; simp

theorem shr_zero (x : BitVec 32) (n : Nat) (h : x.toNat < 2 ^ n) : (asU 64 (x.toNat : Int) >>> n).toNat = 0 := by
  rw [asU64_u32, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt h

theorem two_bytes (x : BitVec 32) :
    (((x &&& 255#32).setWidth 8).toNat : Int) + 256 * (((x >>> 8 &&& 255#32).setWidth 8).toNat : Int) = x.toNat % 65536 := by
  have h (y : BitVec 32) : ((y &&& 255#32).setWidth 8).toNat = y.toNat % 256 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_and]
    show (y.toNat &&& 2 ^ 8 - 1) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [h, h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem level_consts (set : ParamSet) (b : Std.Usize) (lq shift one mask : Std.U32) (h1 : b.val = (params set).b)
    (h2 : lq.val = (params set).log_q) :
    (2 ≤ b.val ∧ b.val ≤ 4 ∧ 15 ≤ lq.val ∧ lq.val ≤ 16 ∧ (params set).len_sec / 8 = b.val * 8 ∧ 4 ≤ 1 <<< b.val % U32.size) ∧
    (shift.val = lq.val - b.val → shift.bv = column set.level 0xd#32 0xd#32 0xc#32 ∧
      (2 ≤ b.val ∧ b.val ≤ 4 ∧ shift.val ≤ 13 ∧ 12 ≤ shift.val ∧ ∀ x : Int, times_b set x = b.val * x) ∧
      (one.val = 1 <<< (shift.val - 1) % U32.size →
        one.bv = column set.level 0x1000#32 0x1000#32 0x800#32 ∧ one.val ≤ 4096)) ∧
    (mask.val = 1 <<< b.val % U32.size - 1 → mask.bv = column set.level 3#32 7#32 0xf#32) := by
  have e (x : Std.U32) (v : BitVec 32) : x.val = v.toNat → x.bv = v := BitVec.eq_of_toNat_eq
  obtain ⟨l, p, ep⟩ := set
  cases l <;> simp only [params, column, times_b] at * <;> rw [h1, h2] <;>
    refine ⟨by simp [U32.size, U32.numBits], fun h => ⟨e _ _ h, by simp [h], fun g => ?_⟩, fun h => e _ _ (by rw [h]; simp [U32.size, U32.numBits])⟩ <;>
    rw [h] at g <;> simp [U32.size, U32.numBits] at g <;> exact ⟨e _ _ g, by omega⟩

theorem slice_all {α : Type} (l : List α) (n : Nat) (h : l.length ≤ n) : l.slice 0 n = l := by
  simp [List.slice, List.take_of_length_le h]

theorem keep_mask (d : BitVec 64) :
    (d ||| 0#64 - d) >>> 63 - 1#64 = if d.toNat = 0 then 0xffffffffffffffff#64 else 0#64 := by
  have h (x : BitVec 64) : x >>> 63 = if x.msb then 1#64 else 0#64 := by
    rw [BitVec.msb_eq_decide]; split <;> rename_i g <;> simp only [decide_eq_true_eq] at g <;> bv_omega
  rw [h, BitVec.msb_or, BitVec.msb_eq_decide, BitVec.msb_eq_decide]
  by_cases g : d.toNat = 0
  · rw [if_pos g, if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq]; bv_omega)]; rfl
  · rw [if_neg g, if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq]; bv_omega)]; rfl

theorem cut16 (x : Seq u8) (n t : Int) (h0 : 0 ≤ n) (h1 : n + 16 ≤ Seq.len x) (h2 : 0 ≤ t) (h3 : t < 16) :
    Seq.index (Seq.take (Seq.skip x n) 16) t = Seq.index x (t + n) := by grind

theorem window_added (x y p : Seq u8) (a f : Nat) (h1 : 2 * (a : Int) + 16 ≤ Seq.len x) (h2 : 2 * (f : Int) + 16 ≤ Seq.len y)
    (hp : Seq.len p = 16)
    (h : ∀ i : Int, 0 ≤ i → i < 8 → word p i = (word (Seq.take (Seq.skip x (2 * a : Nat)) 16) i +
      word (Seq.take (Seq.skip y (2 * f : Nat)) 16) i) % 65536) :
    let z := Seq.add (Seq.take x (2 * a : Nat)) (Seq.add p (Seq.skip (Seq.skip x (2 * a : Nat)) 16))
    Seq.len z = Seq.len x ∧ (∀ i : Int, a ≤ i → i < a + 8 → word z i = (word x i + word y (f + (i - a))) % 65536) ∧
      ∀ i : Int, 0 ≤ i → i < (Seq.len x / 2 : Nat) → ¬((a : Int) ≤ i ∧ i < a + 8) → word z i = word x i := by
  intro z
  have l1 : (Seq.len (Seq.take x (2 * a : Nat)) : Int) = 2 * a := by grind
  have l2 : (Seq.len (Seq.skip x (2 * a : Nat)) : Int) = Seq.len x - 2 * a := by grind
  have l3 : (Seq.len (Seq.skip (Seq.skip x (2 * a : Nat)) 16) : Int) = Seq.len x - 2 * a - 16 := by grind
  have lz : Seq.len z = Seq.len x := by simp only [z, Seq.len_add]; omega
  have i1 (t : Int) (h0 : 0 ≤ t) (h : t < 2 * a) : Seq.index z t = Seq.index x t := by
    rw [Seq.index_add1 _ _ h0 (by omega)]; grind
  have i2 (t : Int) (h0 : 2 * a ≤ t) (h : t < 2 * a + 16) : Seq.index z t = Seq.index p (t - 2 * a) := by
    rw [Seq.index_add2 _ _ (by omega) (by rw [Seq.len_add]; omega), l1, Seq.index_add1 _ _ (by omega) (by omega)]
  have i3 (t : Int) (h0 : 2 * a + 16 ≤ t) (h : t < Seq.len x) : Seq.index z t = Seq.index x t := by
    rw [Seq.index_add2 _ _ (by omega) (by rw [Seq.len_add]; omega), l1, Seq.index_add2 _ _ (by omega) (by omega), hp]
    rw [Seq.skip, Seq.index_subrange _ (by omega) (by omega) (by omega) (by omega) (by omega), Seq.skip,
      Seq.index_subrange _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    congr 1; omega
  refine ⟨lz, fun j h0 h' => ?_, fun j h0 h' h'' => ?_⟩
  swap
  · by_cases g : j < a
    · rw [word, word, i1 _ (by omega) (by omega), i1 _ (by omega) (by omega)]
    · rw [word, word, i3 _ (by omega) (by omega), i3 _ (by omega) (by omega)]
  have e1 : word z j = word p (j - a) := by
    rw [word, word, i2 _ (by omega) (by omega), i2 _ (by omega) (by omega),
      show 2 * j - 2 * a = 2 * (j - a) by omega, show 2 * j + 1 - 2 * a = 2 * (j - a) + 1 by omega]
  clear i1 i2 i3 lz; clear_value z
  have e2 : word (Seq.take (Seq.skip x (2 * a : Nat)) 16) (j - a) = word x j := by
    rw [word, word, cut16 x _ _ (by omega) (by omega) (by omega) (by omega), cut16 x _ _ (by omega) (by omega) (by omega) (by omega),
      show 2 * (j - a) + (2 * a : Nat) = 2 * j by omega, show 2 * (j - a) + 1 + (2 * a : Nat) = 2 * j + 1 by omega]
  have e3 : word (Seq.take (Seq.skip y (2 * f : Nat)) 16) (j - a) = word y (f + (j - a)) := by
    rw [word, word, cut16 y _ _ (by omega) (by omega) (by omega) (by omega), cut16 y _ _ (by omega) (by omega) (by omega) (by omega),
      show 2 * (j - a) + (2 * f : Nat) = 2 * (f + (j - a)) by omega,
      show 2 * (j - a) + 1 + (2 * f : Nat) = 2 * (f + (j - a)) + 1 by omega]
  rw [e1, h _ (by omega) (by omega), e2, e3]

theorem word_stored (c s : Seq u8) (e : Nat) (lo hi : u8) (h : 2 * e + 2 ≤ Seq.len c)
    (hs : s = Seq.update (Seq.update c (2 * e) lo) (2 * e + 1) hi) :
    word s e = lo.toNat + 256 * hi.toNat ∧ ∀ t : Int, t ≠ e → word s t = word c t := by
  subst hs
  refine ⟨?_, fun t ht => ?_⟩
  · rw [word, Seq.index_update_ne _ _ (by omega), Seq.index_update_same _ _ (by omega) (by omega),
      Seq.index_update_same _ _ (by omega) (by rw [Seq.len_update]; omega)]
  · rw [word, word, Seq.index_update_ne _ _ (by omega), Seq.index_update_ne _ _ (by omega),
      Seq.index_update_ne _ _ (by omega), Seq.index_update_ne _ _ (by omega)]

theorem xor_top : ∀ w : BitVec 16, w ^^^ 0x8000#16 = w + 0x8000#16 := by decide +kernel

theorem add16 (u v : BitVec 16) :
    ((u &&& 0x7fff#16) + (v &&& 0x7fff#16)) ^^^ ((u ^^^ v) &&& 0x8000#16) = u + v := by
  have h (y : BitVec 16) : (y &&& 0x7fff#16).toNat = y.toNat % 32768 := Nat.and_two_pow_sub_one_eq_mod _ 15
  have e : (u ^^^ v) &&& 0x8000#16 = if u.msb = v.msb then 0#16 else 0x8000#16 := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    split <;> ext i hi <;> interval_cases i <;> simp_all
  have hu := h u; have hv := h v
  rw [e, BitVec.msb_eq_decide, BitVec.msb_eq_decide]
  split
  · rename_i g; rw [BitVec.xor_zero]; simp only [decide_eq_decide] at g; bv_omega
  · rename_i g; rw [xor_top]; simp only [decide_eq_decide] at g; bv_omega

theorem lane_toNat (z : BitVec 64) (s : Nat) : (z.extractLsb' s 16).toNat = z.toNat / 2 ^ s % 65536 := by
  simp [Nat.shiftRight_eq_div_pow]

theorem quarter_lane (z : BitVec 64) (l : Nat) (h : l < 4) : (quarter z l).toNat = (z.extractLsb' (16 * l) 16).toNat := by
  have := asU64_toNat (16 * l) (by omega) (by omega)
  rw [quarter, show (asU 64 (16 * (l : Int))).toNat = 16 * l by omega, lane_toNat, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 16

theorem lane_low (x : BitVec 64) (l : Nat) (h : l < 4) :
    (x &&& 0x7fff7fff7fff7fff#64).extractLsb' (16 * l) 16 = x.extractLsb' (16 * l) 16 &&& 0x7fff#16 := by
  rw [BitVec.extractLsb'_and]; interval_cases l <;> rfl

theorem quarter_add (x y : BitVec 64) (l : Int) (h0 : 0 ≤ l) (h : l < 4) :
    ((quarter (((x &&& 0x7fff7fff7fff7fff#64) + (y &&& 0x7fff7fff7fff7fff#64)) ^^^ ((x ^^^ y) &&& 0x8000800080008000#64)) l).toNat : Int) =
      (((quarter x l).toNat : Int) + ((quarter y l).toNat : Int)) % 65536 := by
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have h : l < 4 := by omega
  have b (z : BitVec 64) (k : Nat) (hk : k < 4) : (z &&& 0x7fff7fff7fff7fff#64).toNat / 2 ^ (16 * k) % 65536 < 32768 := by
    rw [← lane_toNat, lane_low z k hk, BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have s : ((x &&& 0x7fff7fff7fff7fff#64) + (y &&& 0x7fff7fff7fff7fff#64)).extractLsb' (16 * l) 16 =
      (x &&& 0x7fff7fff7fff7fff#64).extractLsb' (16 * l) 16 + (y &&& 0x7fff7fff7fff7fff#64).extractLsb' (16 * l) 16 := by
    apply BitVec.eq_of_toNat_eq
    have x0 := b x 0; have x1 := b x 1; have x2 := b x 2; have x3 := b x 3
    have y0 := b y 0; have y1 := b y 1; have y2 := b y 2; have y3 := b y 3
    rw [BitVec.toNat_add, lane_toNat, lane_toNat, lane_toNat, BitVec.toNat_add]
    clear b h0
    generalize (x &&& 0x7fff7fff7fff7fff#64).toNat = X at *
    generalize (y &&& 0x7fff7fff7fff7fff#64).toNat = Y at *
    interval_cases l <;> simp only [Nat.reduceMul, Nat.reducePow, Nat.lt_add_one, Nat.reduceLT, forall_const] at * <;> omega
  have m : (0x8000800080008000#64).extractLsb' (16 * l) 16 = 0x8000#16 := by interval_cases l <;> rfl
  rw [quarter_lane _ l h, quarter_lane _ l h, quarter_lane _ l h, BitVec.extractLsb'_xor, s, lane_low _ _ h, lane_low _ _ h,
    BitVec.extractLsb'_and, BitVec.extractLsb'_xor, m, add16, BitVec.toNat_add]
  omega

attribute [local step] slice_index8 slice_update8 and_U8 or_U8 xor_U8 and_U32 or_U32 xor_U32 and_U64 or_U64 xor_U64 shr_U32 shl_U32

@[step] theorem frodo.codec.get_spec (m : Aeneas.Std.Slice Std.U8) (i : Std.Usize)
    (h1 : 2 * (i.val : Int) + 2 ≤ (Seq.len (by8 m.val) : Int)) :
    fastfrodo.frodo.codec.get m i ⦃ r =>
      (r.val : Int) = word (by8 m.val) (i.val : Int) ∧
      r.val < 65536 ⦄ := by
  unfold fastfrodo.frodo.codec.get
  step*
  have : i2.val = i2.bv.toNat := rfl
  have : i5.val = i5.bv.toNat := rfl
  have : i2.bv.toNat < 256 := i2.bv.isLt
  have : i5.bv.toNat < 256 := i5.bv.isLt
  rw [word, show 2 * (i.val : Int) = i1.val by omega, show (i1.val : Int) + 1 = i4.val by omega, ← i2_post, ← i5_post]
  omega

@[step] theorem frodo.codec.load_row_loop_spec (u : Aeneas.Std.Slice Std.U8) (at_ b : Std.Usize) (row : Std.U32) (t : Std.Usize)
    (p0 : b.val ≤ 4)
    (p1 : at_.val + b.val ≤ u.length)
    (hi : t.val ≤ b.val ∧ (asU 64 (row.bv.toNat : Int) >>> (8 * t.val)).toNat = 0 ∧
      ∀ s : Int, 0 ≤ s ∧ s < 8 * (t.val : Int) → bit32 row.bv s = Seq.index (bits (by8 u.val)) (8 * (at_.val : Int) + s)) :
    fastfrodo.frodo.codec.load_row_loop u at_ b row t ⦃ r => ∀ s : Int, 0 ≤ s ∧ s < 8 * (b.val : Int) → bit32 r.bv s = Seq.index (bits (by8 u.val)) (8 * (at_.val : Int) + s) ⦄ := by
  unfold fastfrodo.frodo.codec.load_row_loop
  apply loop.spec_decr_nat (measure := fun (row, t) => b.val - t.val)
    (inv := fun (row, t) => t.val ≤ b.val ∧ (asU 64 (row.bv.toNat : Int) >>> (8 * t.val)).toNat = 0 ∧
      ∀ s : Int, 0 ≤ s ∧ s < 8 * (t.val : Int) → bit32 row.bv s = Seq.index (bits (by8 u.val)) (8 * (at_.val : Int) + s)) _ _ _ _ hi
  clear hi row t
  rintro ⟨row, t⟩ ⟨q1, q2, q3⟩
  unfold fastfrodo.frodo.codec.load_row_loop.body
  step*
  have ht : t.val < b.val := by scalar_tac
  have e2 : i3.val = 8 * t.val := by rw [i3_post, i2_post, cast32_val _ (by omega)]
  have hb : byte.val < 256 := by rw [byte_post]; exact i1.bv.isLt
  obtain ⟨a1, a2, a3⟩ := lemma_append row.bv byte.bv i3.bv 8#32 (by simp; omega) (by simp) (by simpa [e2] using q2)
    (shr_zero _ _ (by simpa using hb))
  have e3 : (asU 32 ((i3.bv.toNat : Int) + ((8#32).toNat : Int))).toNat = 8 * t1.val := by
    have := asU32_toNat ((i3.bv.toNat : Int) + ((8#32).toNat : Int)) (by omega) (by simp; omega)
    simp only [BitVec.toNat_ofNat, U32.bv_toNat, UScalar.bv_toNat] at this ⊢; omega
  rw [e3] at a1
  simp only [UScalar.bv_toNat, ← i4_post1, ← row1_post1] at a1 a2 a3
  refine ⟨by omega, a1, fun s h0 h => ?_, by omega⟩
  by_cases hs : s < 8 * t.val
  · rw [a2 s (by omega), q3 s (by omega)]
  · rw [a3 s (by simp; omega), lemma_bit32 _ _ (by omega)]
    have lu : Seq.len (by8 u.val) = u.length := len_by8 _
    have := (lemma_bits_index (by8 u.val) i.val (s - 8 * t.val) (by omega) (by omega)).2
    rw [show 8 * (at_.val : Int) + s = 8 * i.val + (s - 8 * t.val) by omega, this, ← i1_post, e2]
    have : byte.bv.toNat = i1.bv.toNat := byte_post
    erw [this]; push_cast; rfl

@[step] theorem frodo.codec.load_row_spec (u : Aeneas.Std.Slice Std.U8) (at_ : Std.Usize) (b : Std.Usize)
    (h1 : 2 ≤ b.val ∧ b.val ≤ 4)
    (h2 : (at_.val : Int) + (b.val : Int) ≤ (Seq.len (by8 u.val) : Int)) :
    fastfrodo.frodo.codec.load_row u at_ b ⦃ row =>
      (∀ (s : Int), 0 ≤ s ∧ s < 8 * (b.val : Int) → bit32 row.bv s = Seq.index (bits (by8 u.val)) (8 * (at_.val : Int) + s)) ⦄ := by
  unfold fastfrodo.frodo.codec.load_row
  step*
  exact ⟨by scalar_tac, shr_zero _ _ (by simp), fun s h => by simp at h; omega⟩

@[step] theorem frodo.codec.add_message_loop0_loop0_spec (set : fastfrodo.frodo.params.ParamSet) (u c vt e2 : Aeneas.Std.Slice Std.U8) (b : Std.Usize) (shift mask : Std.U32) (i : Std.Usize) (row : Std.U32) (j : Std.Usize) (fr : Std.U32)
    (p0 : b.val = (params (vParamSet set)).b)
    (p1 : shift.bv = column (vParamSet set).level 0xd#32 0xd#32 0xc#32)
    (p2 : mask.bv = column (vParamSet set).level 3#32 7#32 0xf#32)
    (p3 : 2 ≤ b.val ∧ b.val ≤ 4 ∧ shift.val ≤ 13 ∧ 12 ≤ shift.val ∧ ∀ x : Int, times_b (vParamSet set) x = b.val * x)
    (p4 : vt.length = 128 ∧ e2.length = 128 ∧ i.val < 8)
    (p5 : ∀ s : Int, 0 ≤ s ∧ s < 8 * (b.val : Int) → bit32 row.bv s = Seq.index (bits (by8 u.val)) (8 * ((b.val * i.val : Nat) : Int) + s))
    (hi : c.length = 128 ∧ j.val ≤ 8 ∧ fr.val = b.val * j.val ∧
      ∀ r k : Int, 0 ≤ r ∧ 0 ≤ k ∧ k < 8 ∧ 8 * r + k < 8 * i.val + j.val → message_added (vParamSet set) (by8 c.val) (by8 vt.val) (by8 e2.val) (by8 u.val) r k) :
    fastfrodo.frodo.codec.add_message_loop0_loop0 c vt e2 b shift mask i row j fr ⦃ c => c.length = 128 ∧ ∀ r k : Int, 0 ≤ r ∧ r < i.val + 1 ∧ 0 ≤ k ∧ k < 8 → message_added (vParamSet set) (by8 c.val) (by8 vt.val) (by8 e2.val) (by8 u.val) r k ⦄ := by
  unfold fastfrodo.frodo.codec.add_message_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (c, j, fr) => 8 - j.val)
    (inv := fun (c, j, fr) => c.length = 128 ∧ j.val ≤ 8 ∧ fr.val = b.val * j.val ∧
      ∀ r k : Int, 0 ≤ r ∧ 0 ≤ k ∧ k < 8 ∧ 8 * r + k < 8 * i.val + j.val → message_added (vParamSet set) (by8 c.val) (by8 vt.val) (by8 e2.val) (by8 u.val) r k) _ _ _ _ hi
  clear hi c j fr
  rintro ⟨c, j, fr⟩ ⟨q1, q2, q3, q4⟩
  unfold fastfrodo.frodo.codec.add_message_loop0_loop0.body
  have hm : j.val < 8 → b.val * j.val + b.val ≤ 8 * b.val := fun h => by nlinarith
  have hm' : b.val * (j.val + 1) = b.val * j.val + b.val := by ring
  have key (val : BitVec 32) (hj : j.val < 8) (hv : val = row.bv >>> fr.val &&& mask.bv) :=
    lemma_field (vParamSet set) (by8 u.val) row.bv i.val j.val fr.bv mask.bv shift.bv val (by omega) (by omega)
      (by rw [p3.2.2.2.2]; simp [q3]) p1 p2 hv
      (fun s h => by rw [p3.2.2.2.2, p5 s (by omega)]; simp)
  step*
  · have hj : j.val < 8 := by scalar_tac
    have k1 := (key val.bv hj (by erw [val_post1, i1_post1])).1
    simp only [UScalar.bv_toNat, ← i9_post1] at k1
    have t := two_bytes x.bv
    have e13 : i13.bv = (x.bv &&& 255#32).setWidth 8 := by rw [i13_post]; exact congrArg (BitVec.setWidth 8) i10_post1
    have e19 : i19.bv = (x.bv >>> 8 &&& 255#32).setWidth 8 := by
      erw [i19_post, ← i14_post1]; exact congrArg (BitVec.setWidth 8) i15_post1
    rw [← e13, ← e19, UScalar.bv_toNat x] at t
    have c20 := cast32_val b (by omega)
    have hl : Seq.len (by8 c.val) = 128 := by simpa using q1
    refine ⟨by omega, by omega, by rw [from1_post, i20_post, j1_post]; omega, fun r k h0 h1 h2 h3 => ?_, by omega⟩
    have w := word_stored (by8 c.val) (by8 s.val) i11.val i13.bv i19.bv (by omega)
      (by rw [s_post, c1_post, i18_post, i17_post, i12_post, show i16.val = i11.val by omega]; push_cast; rfl)
    unfold message_added
    by_cases hr : 8 * r + k = 8 * i.val + j.val
    · obtain ⟨rfl, rfl⟩ : r = i.val ∧ k = j.val := by omega
      rw [← k1, show 8 * (j.val : Int) + i.val = i3.val by omega, ← i4_post,
        show 8 * (i.val : Int) + j.val = i11.val by omega, w.1, show (i11.val : Int) = i6.val by omega, ← i7_post]
      omega
    · rw [w.2 _ (by omega)]; exact q4 r k (by omega)

@[step] theorem frodo.codec.add_message_loop0_spec (set : fastfrodo.frodo.params.ParamSet) (c vt e2 u : Aeneas.Std.Slice Std.U8) (b : Std.Usize) (shift mask : Std.U32) (i at_ : Std.Usize)
    (p0 : b.val = (params (vParamSet set)).b)
    (p1 : shift.bv = column (vParamSet set).level 0xd#32 0xd#32 0xc#32)
    (p2 : mask.bv = column (vParamSet set).level 3#32 7#32 0xf#32)
    (p3 : 2 ≤ b.val ∧ b.val ≤ 4 ∧ shift.val ≤ 13 ∧ 12 ≤ shift.val ∧ ∀ x : Int, times_b (vParamSet set) x = b.val * x)
    (p4 : vt.length = 128 ∧ e2.length = 128 ∧ u.length = b.val * 8)
    (hi : c.length = 128 ∧ i.val ≤ 8 ∧ at_.val = b.val * i.val ∧
      ∀ r k : Int, 0 ≤ r ∧ r < i.val ∧ 0 ≤ k ∧ k < 8 → message_added (vParamSet set) (by8 c.val) (by8 vt.val) (by8 e2.val) (by8 u.val) r k) :
    fastfrodo.frodo.codec.add_message_loop0 c vt e2 u b shift mask i at_ ⦃ c => c.length = 128 ∧ ∀ r k : Int, 0 ≤ r ∧ r < 8 ∧ 0 ≤ k ∧ k < 8 → message_added (vParamSet set) (by8 c.val) (by8 vt.val) (by8 e2.val) (by8 u.val) r k ⦄ := by
  unfold fastfrodo.frodo.codec.add_message_loop0
  apply loop.spec_decr_nat (measure := fun (c, i, at_) => 8 - i.val)
    (inv := fun (c, i, at_) => c.length = 128 ∧ i.val ≤ 8 ∧ at_.val = b.val * i.val ∧
      ∀ r k : Int, 0 ≤ r ∧ r < i.val ∧ 0 ≤ k ∧ k < 8 → message_added (vParamSet set) (by8 c.val) (by8 vt.val) (by8 e2.val) (by8 u.val) r k) _ _ _ _ hi
  clear hi c i at_
  rintro ⟨c, i, at_⟩ ⟨q1, q2, q3, q4⟩
  unfold fastfrodo.frodo.codec.add_message_loop0.body
  have hm : i.val < 8 → b.val * i.val + b.val ≤ b.val * 8 := fun h => by nlinarith
  have hm' : b.val * (i.val + 1) = b.val * i.val + b.val := by ring
  step*
  case u => exact u
  case p5 => rw [← q3]; exact fun s h => row_post s h.1 h.2
  case hi => exact ⟨q1, by simp, by simp, fun r k h => q4 r k (by simp at h; omega)⟩
  step*
  have hi : i.val < 8 := by scalar_tac
  exact ⟨c1_post, by omega, by rw [i1_post]; omega, fun r k a b c d => c1_post1 r k a (by omega) c d, by omega⟩

@[step] theorem frodo.codec.add_message_spec (set : fastfrodo.frodo.params.ParamSet) (c : Aeneas.Std.Slice Std.U8) (vt : Aeneas.Std.Slice Std.U8) (e2 : Aeneas.Std.Slice Std.U8) (u : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 c.val) = 128)
    (h2 : Seq.len (by8 vt.val) = 128)
    (h3 : Seq.len (by8 e2.val) = 128)
    (h4 : Seq.len (by8 u.val) = (params (vParamSet set)).len_sec / 8) :
    fastfrodo.frodo.codec.add_message set c vt e2 u ⦃ c' =>
      Seq.len (by8 c'.val) = 128 ∧
      mat (params (vParamSet set)) (by8 c'.val) 8 8 = mat_add (params (vParamSet set)) (mat_add (params (vParamSet set)) (transpose (mat (params (vParamSet set)) (by8 vt.val) 8 8)) (smat (by8 e2.val) 8 8)) (encode (params (vParamSet set)) (bits (by8 u.val))) ⦄ := by
  unfold fastfrodo.frodo.codec.add_message
  have L := level_consts (vParamSet set)
  step*
  · have := (L b i3 i3 i3 i3 b_post i3_post).1; rw [i4_post, cast32_val _ (by omega)]; omega
  · have := (L b i3 i3 i3 i3 b_post i3_post).1; omega
  · have := (L b i3 i3 i3 i3 b_post i3_post).1; scalar_tac
  all_goals
    obtain ⟨l1, l2, l3⟩ := L b i3 shift i3 mask b_post i3_post
    have l2 := l2 (by rw [shift_post, i4_post, cast32_val _ (by omega)])
  · exact l2.1
  · exact l3 (by rw [mask_post, i5_post])
  · exact l2.2.1
  · scalar_tac
  · exact ⟨by simpa using c'_post, lemma_add_message _ _ _ _ _ fun i j h => c'_post1 i j h.1 h.2.1 h.2.2.1 h.2.2.2⟩

@[step] theorem frodo.codec.decode_difference_loop0_loop0_spec (set : fastfrodo.frodo.params.ParamSet) (c m : Aeneas.Std.Slice Std.U8) (b : Std.Usize) (shift mask half : Std.U32) (i : Std.Usize) (row : Std.U32) (j : Std.Usize) (to_ : Std.U32)
    (p0 : b.val = (params (vParamSet set)).b)
    (p1 : shift.bv = column (vParamSet set).level 0xd#32 0xd#32 0xc#32)
    (p2 : mask.bv = column (vParamSet set).level 3#32 7#32 0xf#32)
    (p3 : 2 ≤ b.val ∧ b.val ≤ 4 ∧ shift.val ≤ 13 ∧ 12 ≤ shift.val ∧ ∀ x : Int, times_b (vParamSet set) x = b.val * x)
    (p4 : half.bv = column (vParamSet set).level 0x1000#32 0x1000#32 0x800#32 ∧ half.val ≤ 4096)
    (p5 : c.length = 128 ∧ m.length = 128 ∧ i.val < 8)
    (hi : j.val ≤ 8 ∧ to_.val = b.val * j.val ∧ (asU 64 (row.bv.toNat : Int) >>> to_.val).toNat = 0 ∧
      ∀ s : Int, 0 ≤ s ∧ s < to_.val → bit32 row.bv s = Seq.index (decode (params (vParamSet set)) (mat_sub (params (vParamSet set)) (mat (params (vParamSet set)) (by8 c.val) 8 8) (mat (params (vParamSet set)) (by8 m.val) 8 8))) (8 * ((b.val * i.val : Nat) : Int) + s)) :
    fastfrodo.frodo.codec.decode_difference_loop0_loop0 c m b shift mask half i row j to_ ⦃ row => ∀ s : Int, 0 ≤ s ∧ s < 8 * (b.val : Int) → bit32 row.bv s = Seq.index (decode (params (vParamSet set)) (mat_sub (params (vParamSet set)) (mat (params (vParamSet set)) (by8 c.val) 8 8) (mat (params (vParamSet set)) (by8 m.val) 8 8))) (8 * ((b.val * i.val : Nat) : Int) + s) ⦄ := by
  unfold fastfrodo.frodo.codec.decode_difference_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (row, j, to_) => 8 - j.val)
    (inv := fun (row, j, to_) => j.val ≤ 8 ∧ to_.val = b.val * j.val ∧ (asU 64 (row.bv.toNat : Int) >>> to_.val).toNat = 0 ∧
      ∀ s : Int, 0 ≤ s ∧ s < to_.val → bit32 row.bv s = Seq.index (decode (params (vParamSet set)) (mat_sub (params (vParamSet set)) (mat (params (vParamSet set)) (by8 c.val) 8 8) (mat (params (vParamSet set)) (by8 m.val) 8 8))) (8 * ((b.val * i.val : Nat) : Int) + s)) _ _ _ _ hi
  clear hi row j to_
  rintro ⟨row, j, to_⟩ ⟨q1, q2, q3, q4⟩
  unfold fastfrodo.frodo.codec.decode_difference_loop0_loop0.body
  have hm : j.val < 8 → b.val * j.val + b.val ≤ 8 * b.val := fun h => by nlinarith
  have hm' : b.val * (j.val + 1) = b.val * j.val + b.val := by ring
  step*
  have hj : j.val < 8 := by scalar_tac
  have c10 := cast32_val b (by omega)
  obtain ⟨k1, k2⟩ := lemma_decoded_field (vParamSet set) (by8 c.val) (by8 m.val) i.val j.val x.bv half.bv shift.bv mask.bv val.bv
    (by omega) (by omega)
    (by rw [show 8 * (i.val : Int) + j.val = i2.val by omega, ← i3_post, show (i2.val : Int) = i5.val by omega, ← i6_post]
        simp only [UScalar.bv_toNat]; omega) p1 p2 p4.1
    (by rw [asU32_eq i7 _ (by simp only [UScalar.bv_toNat]; omega)]; erw [val_post1, i8_post1]; rfl)
  rw [asU32_eq i10 _ (by rw [i10_post]; omega)] at k1
  have e10 : i10.bv.toNat = b.val := by rw [i10_post]; exact c10
  obtain ⟨a1, a2, a3⟩ := lemma_append row.bv val.bv to_.bv i10.bv (by simp only [UScalar.bv_toNat] at *; omega) (by omega) q3 k1
  rw [asU32_eq to1 _ (by simp only [UScalar.bv_toNat]; omega)] at a1
  simp only [UScalar.bv_toNat, ← i9_post1, ← row1_post1] at a1 a2 a3 e10
  refine ⟨by omega, by rw [j1_post]; omega, a1, fun s h0 h => ?_, by omega⟩
  by_cases hs : s < to_.val
  · rw [a2 s (by omega), q4 s (by omega)]
  · rw [a3 s (by omega), k2 _ (by omega), p3.2.2.2.2]
    congr 1; rw [q2]; push_cast; ring

@[step] theorem frodo.codec.decode_difference_loop0_loop1_spec (d : Seq Int) (len : Nat) (u : Aeneas.Std.Slice Std.U8) (b at_ : Std.Usize) (row : Std.U32) (t : Std.Usize)
    (p0 : b.val ≤ 4 ∧ at_.val + b.val ≤ len ∧ Seq.len d = 8 * len)
    (p1 : ∀ s : Int, 0 ≤ s ∧ s < 8 * (b.val : Int) → bit32 row.bv s = Seq.index d (8 * (at_.val : Int) + s))
    (hi : u.length = len ∧ t.val ≤ b.val ∧ ∀ s : Int, 0 ≤ s ∧ s < at_.val + t.val → Seq.index (by8 u.val) s = Seq.index (bytes d) s) :
    fastfrodo.frodo.codec.decode_difference_loop0_loop1 u b at_ row t ⦃ u => u.length = len ∧ ∀ s : Int, 0 ≤ s ∧ s < at_.val + b.val → Seq.index (by8 u.val) s = Seq.index (bytes d) s ⦄ := by
  unfold fastfrodo.frodo.codec.decode_difference_loop0_loop1
  apply loop.spec_decr_nat (measure := fun (u, t) => b.val - t.val)
    (inv := fun (u, t) => u.length = len ∧ t.val ≤ b.val ∧ ∀ s : Int, 0 ≤ s ∧ s < at_.val + t.val → Seq.index (by8 u.val) s = Seq.index (bytes d) s) _ _ _ _ hi
  clear hi u t
  rintro ⟨u, t⟩ ⟨q1, q2, q3⟩
  unfold fastfrodo.frodo.codec.decode_difference_loop0_loop1.body
  step*
  have ht : t.val < b.val := by scalar_tac
  have ci : i.bv.toNat = t.val := by rw [i_post]; exact cast32_val t (by omega)
  have h3 : i3.val < 256 := by rw [i3_post]; exact Nat.lt_succ_of_le Nat.and_le_right
  have k := lemma_row_byte d row.bv at_.val i.bv byte.bv (by omega) (by omega) (by omega)
    (by rw [asU32_eq i1 _ (by simp only [UScalar.bv_toNat] at *; omega), byte_post]; refine (cast8_bv _ h3).trans ?_; rw [i3_post1, i2_post1]; rfl)
    (fun s h => p1 s (by omega))
  have hl : Seq.len (by8 u.val) = len := by simpa using q1
  refine ⟨by omega, by omega, fun w h0 h => ?_, by omega⟩
  rw [s_post]
  by_cases hw : w = i4.val
  · rw [hw, Seq.index_update_same _ _ (by omega) (by omega), ← k]; congr 1; omega
  · rw [Seq.index_update_ne _ _ hw, q3 w (by omega)]

@[step] theorem frodo.codec.decode_difference_loop0_spec (set : fastfrodo.frodo.params.ParamSet) (u c m : Aeneas.Std.Slice Std.U8) (b : Std.Usize) (shift mask half : Std.U32) (i at_ : Std.Usize)
    (p0 : b.val = (params (vParamSet set)).b)
    (p1 : shift.bv = column (vParamSet set).level 0xd#32 0xd#32 0xc#32)
    (p2 : mask.bv = column (vParamSet set).level 3#32 7#32 0xf#32)
    (p3 : 2 ≤ b.val ∧ b.val ≤ 4 ∧ shift.val ≤ 13 ∧ 12 ≤ shift.val ∧ ∀ x : Int, times_b (vParamSet set) x = b.val * x)
    (p4 : half.bv = column (vParamSet set).level 0x1000#32 0x1000#32 0x800#32 ∧ half.val ≤ 4096)
    (p5 : c.length = 128 ∧ m.length = 128)
    (hi : u.length = b.val * 8 ∧ i.val ≤ 8 ∧ at_.val = b.val * i.val ∧
      ∀ s : Int, 0 ≤ s ∧ s < at_.val → Seq.index (by8 u.val) s = Seq.index (bytes (decode (params (vParamSet set)) (mat_sub (params (vParamSet set)) (mat (params (vParamSet set)) (by8 c.val) 8 8) (mat (params (vParamSet set)) (by8 m.val) 8 8)))) s) :
    fastfrodo.frodo.codec.decode_difference_loop0 u c m b shift mask half i at_ ⦃ u => u.length = b.val * 8 ∧ ∀ s : Int, 0 ≤ s ∧ s < b.val * 8 → Seq.index (by8 u.val) s = Seq.index (bytes (decode (params (vParamSet set)) (mat_sub (params (vParamSet set)) (mat (params (vParamSet set)) (by8 c.val) 8 8) (mat (params (vParamSet set)) (by8 m.val) 8 8)))) s ⦄ := by
  unfold fastfrodo.frodo.codec.decode_difference_loop0
  apply loop.spec_decr_nat (measure := fun (u, i, at_) => 8 - i.val)
    (inv := fun (u, i, at_) => u.length = b.val * 8 ∧ i.val ≤ 8 ∧ at_.val = b.val * i.val ∧
      ∀ s : Int, 0 ≤ s ∧ s < at_.val → Seq.index (by8 u.val) s = Seq.index (bytes (decode (params (vParamSet set)) (mat_sub (params (vParamSet set)) (mat (params (vParamSet set)) (by8 c.val) 8 8) (mat (params (vParamSet set)) (by8 m.val) 8 8)))) s) _ _ _ _ hi
  clear hi u i at_
  rintro ⟨u, i, at_⟩ ⟨q1, q2, q3, q4⟩
  unfold fastfrodo.frodo.codec.decode_difference_loop0.body
  have hm : i.val < 8 → b.val * i.val + b.val ≤ b.val * 8 := fun h => by nlinarith
  have hm' : b.val * (i.val + 1) = b.val * i.val + b.val := by ring
  have hd := lemma_decode_len (vParamSet set) (mat_sub (params (vParamSet set)) (mat (params (vParamSet set)) (by8 c.val) 8 8) (mat (params (vParamSet set)) (by8 m.val) 8 8))
  rw [p3.2.2.2.2] at hd
  step*
  case d => exact (decode (params (vParamSet set)) (mat_sub (params (vParamSet set)) (mat (params (vParamSet set)) (by8 c.val) 8 8) (mat (params (vParamSet set)) (by8 m.val) 8 8)))
  case len => exact b.val * 8
  · exact ⟨by simp, by simp, shr_zero _ _ (by simp), fun s h => by simp at h; omega⟩
  · scalar_tac
  · rw [q3]; exact fun s h => row_post s h.1 h.2
  · exact ⟨q1, by simp, fun s h => q4 s (by simpa using h)⟩
  step*
  have hi : i.val < 8 := by scalar_tac
  exact ⟨u1_post, by omega, by rw [i1_post]; omega, fun s a b => u1_post1 s a (by omega), by omega⟩

@[step] theorem frodo.codec.decode_difference_spec (set : fastfrodo.frodo.params.ParamSet) (u : Aeneas.Std.Slice Std.U8) (c : Aeneas.Std.Slice Std.U8) (m : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 u.val) = (params (vParamSet set)).len_sec / 8)
    (h2 : Seq.len (by8 c.val) = 128)
    (h3 : Seq.len (by8 m.val) = 128) :
    fastfrodo.frodo.codec.decode_difference set u c m ⦃ u' =>
      Seq.len (by8 u'.val) = Seq.len (by8 u.val) ∧
      (by8 u'.val) = bytes (decode (params (vParamSet set)) (mat_sub (params (vParamSet set)) (mat (params (vParamSet set)) (by8 c.val) 8 8) (mat (params (vParamSet set)) (by8 m.val) 8 8))) ⦄ := by
  unfold fastfrodo.frodo.codec.decode_difference
  have L := level_consts (vParamSet set)
  step*
  · have := (L b i2 i2 i2 i2 b_post i2_post).1; rw [i3_post, cast32_val _ (by omega)]; omega
  · have := (L b i2 i2 i2 i2 b_post i2_post).1; omega
  · have := (L b i2 i2 i2 i2 b_post i2_post).1; scalar_tac
  · have := (L b i2 i2 i2 i2 b_post i2_post).1; have := cast32_val b (by omega); scalar_tac
  · have := (L b i2 i2 i2 i2 b_post i2_post).1; omega
  all_goals
    obtain ⟨l1, l2, l3⟩ := L b i2 shift half mask b_post i2_post
    have l2 := l2 (by rw [shift_post, i3_post, cast32_val _ (by omega)])
  · exact l2.1
  · exact l3 (by rw [mask_post, i4_post])
  · exact l2.2.1
  · exact l2.2.2 (by rw [half_post, i5_post])
  · exact ⟨by scalar_tac, by simp, by simp, fun s h => by simp at h; omega⟩
  · have hd := lemma_decode_len (vParamSet set) (mat_sub (params (vParamSet set)) (mat (params (vParamSet set)) (by8 c.val) 8 8) (mat (params (vParamSet set)) (by8 m.val) 8 8))
    rw [l2.2.1.2.2.2.2] at hd
    have hb := lemma_bytes_len (decode (params (vParamSet set)) (mat_sub (params (vParamSet set)) (mat (params (vParamSet set)) (by8 c.val) 8 8) (mat (params (vParamSet set)) (by8 m.val) 8 8)))
    have hl : Seq.len (by8 u'.val) = b.val * 8 := by simpa using u'_post
    exact ⟨by omega, Seq.ext (by omega) fun s h0 h => u'_post1 s h0 (by omega)⟩

@[step] theorem frodo.codec.add4_spec (x : Std.U64) (y : Std.U64)  :
    fastfrodo.frodo.codec.add4 x y ⦃ r =>
      (∀ (l : Int), 0 ≤ l ∧ l < 4 → ((quarter r.bv l).toNat : Int) = (((quarter x.bv l).toNat : Int) + ((quarter y.bv l).toNat : Int)) % 65536) ⦄ := by
  unfold fastfrodo.frodo.codec.add4
  step*
  · have : a.val ≤ 9223231297218904063 := by rw [a_post]; exact Nat.and_le_right
    have : b.val ≤ 9223231297218904063 := by rw [b_post]; exact Nat.and_le_right
    scalar_tac
  · intro l h0 h
    have : low.bv = a.bv + b.bv := BitVec.eq_of_toNat_eq (by
      have := low.bv.isLt
      rw [BitVec.toNat_add]; simp only [UScalar.bv_toNat] at *; rw [← low_post, Nat.mod_eq_of_lt this])
    rw [← quarter_add x.bv y.bv l h0 h, show U64.bv (low ^^^ i1) = low.bv ^^^ i1.bv from rfl, this, a_post1, b_post1, i1_post1, i_post1]; rfl

@[step] theorem frodo.codec.add8_spec (x : Aeneas.Std.Slice Std.U8) (y : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 x.val) = 16)
    (h2 : Seq.len (by8 y.val) = 16) :
    fastfrodo.frodo.codec.add8 x y ⦃ x' =>
      Seq.len (by8 x'.val) = 16 ∧
      (∀ (i : Int), 0 ≤ i ∧ i < 8 → word (by8 x'.val) i = (word (by8 x.val) i + word (by8 y.val) i) % 65536) ⦄ := by
  unfold fastfrodo.frodo.codec.add8
  step*
  have x0 := lemma_quarters (by8 x.val) 0
  have x4 := lemma_quarters (by8 x.val) 4
  have y0 := lemma_quarters (by8 y.val) 0
  have y4 := lemma_quarters (by8 y.val) 4
  obtain ⟨s1, s2⟩ := lemma_stored (by8 x.val) (by8 x1.val) 0 a.bv (by omega) (by omega) x1_post
    (fun j h => x1_post1 j h.1 h.2) (fun j h => x1_post2 j h.1 h.2.1 h.2.2)
  obtain ⟨t1, t2⟩ := lemma_stored (by8 x1.val) (by8 x'.val) 4 b.bv (by omega) (by omega) x'_post
    (fun j h => x'_post1 j h.1 h.2) (fun j h => x'_post2 j h.1 h.2.1 h.2.2)
  refine ⟨by omega, fun i h0 h => ?_⟩
  by_cases hi : i < 4
  · rw [t2 i (by omega), s1 i (by omega), a_post _ (by omega) (by omega), i_post, i1_post]
    have := x0 (i - 0) (by omega); have := y0 (i - 0) (by omega); simp_all
  · rw [t1 i (by omega), b_post _ (by omega) (by omega), i2_post, i3_post]
    have := x4 (i - 4) (by omega); have := y4 (i - 4) (by omega); simp_all

@[step] theorem frodo.codec.add8_at_spec (x : Aeneas.Std.Slice Std.U8) (at_ : Std.Usize) (y : Aeneas.Std.Slice Std.U8) (from_ : Std.Usize)
    (h1 : 2 * (at_.val : Int) + 16 ≤ (Seq.len (by8 x.val) : Int) ∧ Seq.len (by8 x.val) ≤ 65536)
    (h2 : 2 * (from_.val : Int) + 16 ≤ (Seq.len (by8 y.val) : Int) ∧ Seq.len (by8 y.val) ≤ 65536) :
    fastfrodo.frodo.codec.add8_at x at_ y from_ ⦃ x' =>
      Seq.len (by8 x'.val) = Seq.len (by8 x.val) ∧
      (∀ (i : Int), (at_.val : Int) ≤ i ∧ i < (at_.val : Int) + 8 → word (by8 x'.val) i = (word (by8 x.val) i + word (by8 y.val) ((from_.val : Int) + (i - (at_.val : Int)))) % 65536) ∧
      (∀ (i : Int), 0 ≤ i ∧ i < ((Seq.len (by8 x.val) / 2 : Nat) : Int) ∧ ¬((at_.val : Int) ≤ i ∧ i < (at_.val : Int) + 8) → word (by8 x'.val) i = word (by8 x.val) i) ⦄ := by
  unfold fastfrodo.frodo.codec.add8_at
  have lx : Seq.len (by8 x.val) = x.length := len_by8 _
  have ly : Seq.len (by8 y.val) = y.length := len_by8 _
  step*
  any_goals (show 16 ≤ _; omega)
  obtain ⟨b1, b2⟩ := p1_post4 p2 s1 (by simpa using p2_post) p1_post1
  obtain ⟨c1, c2⟩ := s_post4 s (split_at_mut_back1 (p2, s1)) s_post (by omega)
  have es : by8 s.val = Seq.take (by8 x.val) i.val := by grind
  have ep : by8 p.val = Seq.skip (by8 x.val) i.val := by grind
  have e1 : by8 p1.val = Seq.take (by8 p.val) 16 := by grind
  have e2 : by8 s1.val = Seq.skip (by8 p.val) 16 := by grind
  have er : by8 r.val = Seq.skip (by8 y.val) i1.val := by grind
  have e3 : by8 r1.val = Seq.take (by8 r.val) 16 := by grind
  rw [c1, b1, by8_append, by8_append, es, e2, ep, i_post]
  rw [e1, e3, ep, er, i_post, i1_post] at p2_post1
  exact window_added _ _ _ _ _ h1.1 h2.1 p2_post p2_post1

@[step] theorem frodo.codec.add_words_loop_spec (x : Seq u8) (lanes : Std.Usize) (p r : Aeneas.Std.Slice Std.U8) (l : Std.Usize)
    (p0 : 8 * lanes.val = r.length ∧ r.length ≤ 65536)
    (hi : p.length = r.length ∧ l.val ≤ lanes.val ∧
      (∀ i : Int, 0 ≤ i ∧ i < 4 * (l.val : Int) → word (by8 p.val) i = (word x i + word (by8 r.val) i) % 65536) ∧
      ∀ i : Int, 4 * (l.val : Int) ≤ i ∧ i < 4 * (lanes.val : Int) → word (by8 p.val) i = word x i) :
    fastfrodo.frodo.codec.add_words_loop lanes p r l ⦃ p => p.length = r.length ∧ ∀ i : Int, 0 ≤ i ∧ i < 4 * (lanes.val : Int) → word (by8 p.val) i = (word x i + word (by8 r.val) i) % 65536 ⦄ := by
  unfold fastfrodo.frodo.codec.add_words_loop
  apply loop.spec_decr_nat (measure := fun (p, l) => lanes.val - l.val)
    (inv := fun (p, l) => p.length = r.length ∧ l.val ≤ lanes.val ∧
      (∀ i : Int, 0 ≤ i ∧ i < 4 * (l.val : Int) → word (by8 p.val) i = (word x i + word (by8 r.val) i) % 65536) ∧
      ∀ i : Int, 4 * (l.val : Int) ≤ i ∧ i < 4 * (lanes.val : Int) → word (by8 p.val) i = word x i) _ _ _ _ hi
  clear hi p l
  rintro ⟨p, l⟩ ⟨q1, q2, q3, q4⟩
  unfold fastfrodo.frodo.codec.add_words_loop.body
  step*
  have hl : l.val < lanes.val := by scalar_tac
  have e : (i.val : Int) = 2 * (4 * l.val) := by omega
  have x0 := lemma_quarters (by8 p.val) (4 * l.val)
  have y0 := lemma_quarters (by8 r.val) (4 * l.val)
  have lp : Seq.len (by8 p.val) = r.length := by simpa using q1
  rw [e] at i1_post i2_post p1_post1 p1_post2
  obtain ⟨s1, s2⟩ := lemma_stored (by8 p.val) (by8 p1.val) (4 * l.val) v.bv (by omega) (by omega) p1_post
    (fun j h => p1_post1 j h.1 h.2) (fun j h => p1_post2 j h.1 h.2.1 h.2.2)
  refine ⟨by scalar_tac, by omega, fun j h0 h => ?_, fun j h0 h => ?_, by omega⟩
  · by_cases hj : j < 4 * l.val
    · rw [s2 j (by omega), q3 j (by omega)]
    · rw [s1 j (by omega), v_post _ (by omega) (by omega), i1_post, i2_post, x0 _ (by omega), y0 _ (by omega),
        show 4 * (l.val : Int) + (j - 4 * l.val) = j by omega, q4 j (by omega)]
  · rw [s2 j (by omega), q4 j (by omega)]

@[step] theorem frodo.codec.add_words_spec (x : Aeneas.Std.Slice Std.U8) (y : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 x.val) = Seq.len (by8 y.val))
    (h2 : Seq.len (by8 y.val) % 128 = 0)
    (h3 : Seq.len (by8 y.val) ≤ 65536) :
    fastfrodo.frodo.codec.add_words x y ⦃ x' =>
      Seq.len (by8 x'.val) = Seq.len (by8 x.val) ∧
      (∀ (i : Int), 0 ≤ i ∧ i < ((Seq.len (by8 y.val) / 2 : Nat) : Int) → word (by8 x'.val) i = (word (by8 x.val) i + word (by8 y.val) i) % 65536) ⦄ := by
  unfold fastfrodo.frodo.codec.add_words
  have lx : Seq.len (by8 x.val) = x.length := len_by8 _
  have ly : Seq.len (by8 y.val) = y.length := len_by8 _
  step*
  case x => exact by8 x.val
  all_goals
    have l1 : y.len.val = y.length := by simp
    have ep : p.val = x.val := by rw [p_post2, List.take_of_length_le (show x.length ≤ _ by omega)]
    have er : r.val = y.val := r_post.trans (slice_all _ _ (show y.length ≤ _ by omega))
  · exact ⟨by omega, by simp, fun j h => by simp at h; omega, fun j h => by rw [ep]⟩
  · obtain ⟨b1, b2⟩ := p_post4 p1 s (by omega) p_post1
    have : s.val = [] := List.eq_nil_of_length_eq_zero (show s.length = 0 by omega)
    have l2 : Seq.len (by8 p1.val) = p1.length := len_by8 _
    rw [b1, this, List.append_nil]
    exact ⟨by omega, fun j h0 h => er ▸ p1_post1 j h0 (by omega)⟩

@[step] theorem frodo.codec.add_tiles_loop0_loop0_spec (x0 : Seq u8) (x tiles : Aeneas.Std.Slice Std.U8) (n k row j : Std.Usize)
    (p0 : valid_n n.val)
    (p1 : k.val < 8 ∧ row.val = k.val * n.val ∧ row.val + n.val ≤ 8 * n.val ∧ tiles.length = 16 * n.val)
    (hi : x.length = 16 * n.val ∧ j.val ≤ n.val ∧ j.val % 8 = 0 ∧ tiles_added x0 (by8 x.val) (by8 tiles.val) n.val (row.val + j.val)) :
    fastfrodo.frodo.codec.add_tiles_loop0_loop0 x tiles n k row j ⦃ x => x.length = 16 * n.val ∧ tiles_added x0 (by8 x.val) (by8 tiles.val) n.val (row.val + n.val) ⦄ := by
  unfold fastfrodo.frodo.codec.add_tiles_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (x, j) => n.val - j.val)
    (inv := fun (x, j) => x.length = 16 * n.val ∧ j.val ≤ n.val ∧ j.val % 8 = 0 ∧ tiles_added x0 (by8 x.val) (by8 tiles.val) n.val (row.val + j.val)) _ _ _ _ hi
  clear hi x j
  rintro ⟨x, j⟩ ⟨q1, q2, q3, q4⟩
  unfold fastfrodo.frodo.codec.add_tiles_loop0_loop0.body
  have hn : n.val = 640 ∨ n.val = 976 ∨ n.val = 1344 := p0
  step*
  · scalar_tac
  · scalar_tac
  have hj : j.val < n.val := by scalar_tac
  have er : (row.val : Int) = k.val * n.val := by rw [p1.2.1]; push_cast; rfl
  have := lemma_tiles_step x0 (by8 x.val) (by8 x1.val) (by8 tiles.val) n.val k.val j.val p0 (by omega) (by omega) (by omega)
    (by simpa using q1) (er ▸ q4) (fun t h => by rw [x1_post1 t (by omega) (by omega)]; congr 3; omega)
    (fun t h => x1_post2 t h.1 h.2.1 (by omega))
  refine ⟨by scalar_tac, by omega, by omega, ?_, by omega⟩
  rw [show (row.val : Int) + j1.val = k.val * n.val + j.val + 8 by omega]; exact this

@[step] theorem frodo.codec.add_tiles_loop0_spec (x0 : Seq u8) (x tiles : Aeneas.Std.Slice Std.U8) (n k row : Std.Usize)
    (p0 : valid_n n.val)
    (p1 : tiles.length = 16 * n.val)
    (hi : x.length = 16 * n.val ∧ k.val ≤ 8 ∧ row.val = k.val * n.val ∧ tiles_added x0 (by8 x.val) (by8 tiles.val) n.val row.val) :
    fastfrodo.frodo.codec.add_tiles_loop0 x tiles n k row ⦃ x => x.length = 16 * n.val ∧ tiles_added x0 (by8 x.val) (by8 tiles.val) n.val ((8 * n.val : Nat) : Int) ⦄ := by
  unfold fastfrodo.frodo.codec.add_tiles_loop0
  apply loop.spec_decr_nat (measure := fun (x, k, row) => 8 - k.val)
    (inv := fun (x, k, row) => x.length = 16 * n.val ∧ k.val ≤ 8 ∧ row.val = k.val * n.val ∧ tiles_added x0 (by8 x.val) (by8 tiles.val) n.val row.val) _ _ _ _ hi
  clear hi x k row
  rintro ⟨x, k, row⟩ ⟨q1, q2, q3, q4⟩
  unfold fastfrodo.frodo.codec.add_tiles_loop0.body
  have hn : n.val = 640 ∨ n.val = 976 ∨ n.val = 1344 := p0
  have hm : k.val < 8 → k.val * n.val + n.val ≤ 8 * n.val := fun h => by nlinarith
  have hm' : (k.val + 1) * n.val = k.val * n.val + n.val := by ring
  step*
  case x0 => exact x0
  case hi => exact ⟨q1, by simp, by simp, by simpa using q4⟩
  all_goals try step*

@[step] theorem frodo.codec.add_tiles_spec (x : Aeneas.Std.Slice Std.U8) (tiles : Aeneas.Std.Slice Std.U8) (n : Std.Usize)
    (h1 : valid_n n.val)
    (h2 : (Seq.len (by8 x.val) : Int) = 16 * (n.val : Int))
    (h3 : (Seq.len (by8 tiles.val) : Int) = 16 * (n.val : Int)) :
    fastfrodo.frodo.codec.add_tiles x tiles n ⦃ x' =>
      Seq.len (by8 x'.val) = Seq.len (by8 x.val) ∧
      (∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < (n.val : Int) → word (by8 x'.val) (k * (n.val : Int) + j) = (word (by8 x.val) (k * (n.val : Int) + j) + word (by8 tiles.val) (place true n.val k j)) % 65536) ⦄ := by
  unfold fastfrodo.frodo.codec.add_tiles
  step*
  case x0 => exact by8 x.val
  · exact ⟨by scalar_tac, by simp, by simp, by simpa using lemma_tiles_start _ _ _⟩
  · exact ⟨by scalar_tac, fun k j a b c d => lemma_tiles_end _ _ _ _ x'_post1 k j ⟨a, b, c, d⟩⟩

@[step] theorem frodo.codec.difference_loop_spec (set : ParamSet) (lanes : Std.Usize) (p r : Aeneas.Std.Slice Std.U8) (acc : Std.U64) (l : Std.Usize)
    (p0 : 8 * lanes.val = p.length ∧ r.length = p.length)
    (hi : l.val ≤ lanes.val ∧ ((acc.bv &&& in_use set).toNat = 0 ↔ all_agree set (by8 p.val) (by8 r.val) (4 * (l.val : Int)))) :
    fastfrodo.frodo.codec.difference_loop lanes p r acc l ⦃ acc => ((acc.bv &&& in_use set).toNat = 0 ↔ all_agree set (by8 p.val) (by8 r.val) (4 * (lanes.val : Int))) ⦄ := by
  unfold fastfrodo.frodo.codec.difference_loop
  apply loop.spec_decr_nat (measure := fun (acc, l) => lanes.val - l.val)
    (inv := fun (acc, l) => l.val ≤ lanes.val ∧ ((acc.bv &&& in_use set).toNat = 0 ↔ all_agree set (by8 p.val) (by8 r.val) (4 * (l.val : Int)))) _ _ _ _ hi
  clear hi acc l
  rintro ⟨acc, l⟩ ⟨q1, q2⟩
  unfold fastfrodo.frodo.codec.difference_loop.body
  step*
  have := lemma_difference_step set (by8 p.val) (by8 r.val) l.val acc.bv (by omega) q2
  refine ⟨by scalar_tac, ?_, by scalar_tac⟩
  erw [acc1_post1, i3_post1, i1_post, i2_post, i_post, l1_post]; push_cast; exact this

@[step] theorem frodo.codec.difference_spec (set : fastfrodo.frodo.params.ParamSet) (x : Aeneas.Std.Slice Std.U8) (y : Aeneas.Std.Slice Std.U8) (n1 : Nat) (n2 : Nat)
    (h1 : Seq.len (by8 x.val) = Seq.len (by8 y.val))
    (h2 : Seq.len (by8 x.val) = 2 * (n1 * n2))
    (h3 : Seq.len (by8 x.val) % 32 = 0) :
    fastfrodo.frodo.codec.difference set x y ⦃ r =>
      (r.val = 0 ↔ mat (params (vParamSet set)) (by8 x.val) n1 n2 = mat (params (vParamSet set)) (by8 y.val) n1 n2) ⦄ := by
  unfold fastfrodo.frodo.codec.difference
  step*
  case set => exact vParamSet set
  all_goals
    have lx : Seq.len (by8 x.val) = x.length := len_by8 _
    have ly : Seq.len (by8 y.val) = y.length := len_by8 _
    have l1 : x.len.val = x.length := by simp
    have ep : p.val = x.val := p_post.trans (slice_all _ _ (show x.length ≤ _ by omega))
    have er : r.val = y.val := r_post.trans (slice_all _ _ (show y.length ≤ _ by omega))
    obtain ⟨m1, m2, m3⟩ := lemma_same_matrix (vParamSet set) (by8 x.val) (by8 y.val) n1 n2 h2 h1.symm h3
  · rw [ep, er]; exact ⟨by simp, by simpa using m2⟩
  · rw [← m3, lx, ← l1, ← lanes_post, ← ep, ← er, ← acc_post]
    cases h : set.level <;> step* <;> simp only [in_use, vParamSet, h, vLevel, column] <;> subst_vars <;> rfl

@[step] theorem frodo.codec.excess_loop_spec (set : ParamSet) (d : Std.U64) (lanes : Std.Usize) (p : Aeneas.Std.Slice Std.U8) (acc : Std.U64) (l : Std.Usize)
    (p0 : 8 * lanes.val = p.length)
    (p1 : d.bv = four set)
    (hi : l.val ≤ lanes.val ∧ ((acc.bv &&& 0x8000800080008000#64).toNat = 0 ↔ all_within (by8 p.val) (params set).d (4 * (l.val : Int)))) :
    fastfrodo.frodo.codec.excess_loop d lanes p acc l ⦃ acc => ((acc.bv &&& 0x8000800080008000#64).toNat = 0 ↔ all_within (by8 p.val) (params set).d (4 * (lanes.val : Int))) ⦄ := by
  unfold fastfrodo.frodo.codec.excess_loop
  apply loop.spec_decr_nat (measure := fun (acc, l) => lanes.val - l.val)
    (inv := fun (acc, l) => l.val ≤ lanes.val ∧ ((acc.bv &&& 0x8000800080008000#64).toNat = 0 ↔ all_within (by8 p.val) (params set).d (4 * (l.val : Int)))) _ _ _ _ hi
  clear hi acc l
  rintro ⟨acc, l⟩ ⟨q1, q2⟩
  unfold fastfrodo.frodo.codec.excess_loop.body
  step*
  have := lemma_excess_step set (by8 p.val) l.val acc.bv (by omega) q2
  refine ⟨by scalar_tac, ?_, by scalar_tac⟩
  have e : i8.bv = outside (le64_at (by8 p.val) (8 * l.val)) (four set) := by
    have hS : U64.bv (~~~fastfrodo.frodo.codec.SIGNS) = ~~~0x8000800080008000#64 := by
      unfold fastfrodo.frodo.codec.SIGNS; rfl
    have h4 : U64.bv i4 = ~~~U64.bv x := by rw [i4_post]; rfl
    have h6 : U64.bv i6 = ~~~U64.bv near := by rw [i6_post]; rfl
    have ho : U64.bv over = U64.bv low + U64.bv i3 := by rw [over_post]; rfl
    have hn : U64.bv near = U64.bv low + U64.bv d := by rw [near_post]; rfl
    rw [i8_post1, i5_post1, i7_post1, h4, h6, ho, hn, i3_post1, low_post1, i1_post, i2_post, hS, x_post, i_post, p1]
    rfl
  erw [acc1_post1, e, l1_post]; push_cast; exact this

@[step] theorem frodo.codec.excess_spec (set : fastfrodo.frodo.params.ParamSet) (st : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 st.val) = 16 * (params (vParamSet set)).n) :
    fastfrodo.frodo.codec.excess set st ⦃ r =>
      (r.val = 0 ↔ all_within (by8 st.val) ((params (vParamSet set)).d : Int) (8 * ((params (vParamSet set)).n : Int))) ⦄ := by
  unfold fastfrodo.frodo.codec.excess fastfrodo.frodo.codec.SIGNS
  have lx : Seq.len (by8 st.val) = st.length := len_by8 _
  have l1 : st.len.val = st.length := by simp
  obtain ⟨m1, m2⟩ := lemma_excess_start (by8 st.val) (params (vParamSet set)).d
  cases h : set.level <;> step*
  all_goals try exact vParamSet set
  all_goals have ep : p.val = st.val := p_post.trans (slice_all _ _ (show st.length ≤ _ by omega))
  all_goals first
    | (simp only [four, vParamSet, h, vLevel, column]; rfl)
    | (rw [ep]; exact ⟨by simp, by simpa using m1⟩)
    | (rw [show 8 * ((params (vParamSet set)).n : Int) = 4 * lanes.val by omega, ← ep, ← acc_post]; rfl)

@[step] theorem frodo.codec.select_loop_spec (c : Prop) [Decidable c] (out same other : Aeneas.Std.Slice Std.U8) (keep : Std.U64) (at_ : Std.Usize)
    (p0 : other.length = same.length ∧ same.length % 8 = 0)
    (p1 : keep.bv = if c then 0xffffffffffffffff#64 else 0#64)
    (hi : out.length = same.length ∧ at_.val ≤ same.length ∧ at_.val % 8 = 0 ∧
      ∀ j : Int, 0 ≤ j ∧ j < at_.val → Seq.index (by8 out.val) j = Seq.index (if c then by8 same.val else by8 other.val) j) :
    fastfrodo.frodo.codec.select_loop out same other keep at_ ⦃ out => by8 out.val = if c then by8 same.val else by8 other.val ⦄ := by
  unfold fastfrodo.frodo.codec.select_loop
  apply loop.spec_decr_nat (measure := fun (out, at_) => same.length - at_.val)
    (inv := fun (out, at_) => out.length = same.length ∧ at_.val ≤ same.length ∧ at_.val % 8 = 0 ∧
      ∀ j : Int, 0 ≤ j ∧ j < at_.val → Seq.index (by8 out.val) j = Seq.index (if c then by8 same.val else by8 other.val) j) _ _ _ _ hi
  clear hi out at_
  rintro ⟨out, at_⟩ ⟨q1, q2, q3, q4⟩
  unfold fastfrodo.frodo.codec.select_loop.body
  have lo : Seq.len (by8 out.val) = out.length := len_by8 _
  step*
  · have ha : at_.val < out.length := by scalar_tac
    have l1 : Seq.len (by8 out1.val) = out1.length := len_by8 _
    have ev : v.bv = le64_at (if c then by8 same.val else by8 other.val) at_.val := by
      erw [v_post, i3_post1, i2_post1, i1_post1, p1, x_post, y_post]
      split
      · rw [show 0xffffffffffffffff#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]; ext k hk; simp only [BitVec.getElem_xor]; grind
      · simp
    refine ⟨by omega, by omega, by omega, fun j h0 h => ?_, by omega⟩
    by_cases hj : j < at_.val
    · rw [out1_post2 j h0 (by omega) (by omega), q4 j ⟨h0, hj⟩]
    · rw [out1_post1 j (by omega) (by omega), ev, ← lemma_word_bytes _ _ j (by omega)]
  · have ha : ¬at_.val < out.length := by scalar_tac
    have : Seq.len (by8 same.val) = same.length := len_by8 _
    have : Seq.len (by8 other.val) = other.length := len_by8 _
    exact Seq.ext (by split <;> omega) fun j h0 h => q4 j (by omega)

@[step] theorem frodo.codec.select_spec (diff : Std.U64) (out : Aeneas.Std.Slice Std.U8) (same : Aeneas.Std.Slice Std.U8) (other : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 same.val) = Seq.len (by8 out.val))
    (h2 : Seq.len (by8 other.val) = Seq.len (by8 out.val))
    (h3 : Seq.len (by8 out.val) % 8 = 0) :
    fastfrodo.frodo.codec.select diff out same other ⦃ out' =>
      (by8 out'.val) = (if diff.val = 0 then (by8 same.val) else (by8 other.val)) ⦄ := by
  unfold fastfrodo.frodo.codec.select
  step*
  case c => exact diff.val = 0
  case inst => infer_instance
  · subst keep_post i4_post i3_post top_post i_post
    simp only [core.num.U64.wrapping_sub_bv_eq]
    refine Eq.trans ?_ (keep_mask diff.bv)
    refine congrArg (· - 1#64) (i2_post1.trans (congrArg (fun t : BitVec 64 => t >>> 63) (i1_post1.trans ?_)))
    simp only [core.num.U64.wrapping_sub_bv_eq]; rfl
  · exact ⟨by scalar_tac, by simp, by simp, fun j h => by simp at h; omega⟩
  · assumption

end FrodoAsm.Verus.Kem
