import Aeneas
/-! # Masks, shifts and casts of Aeneas's scalars

A mask is a word of all ones or of zeros, which code in constant time makes by arithmetic in place of a branch. Mask m c
says that m is all ones if c holds and zero if not. The lemmas give each use of a mask as a choice on c. -/
namespace Rust.Scalar
open Aeneas Aeneas.Std Result

/-! ## Masks on unsigned words -/
def Mask {ty : UScalarTy} (m : UScalar ty) (c : Prop) [Decidable c] : Prop :=
  m.bv = if c then BitVec.allOnes ty.numBits else 0
section
variable {ty : UScalarTy} {m m' : UScalar ty} {c c' : Prop} [Decidable c] [Decidable c']
theorem ueq {x y : UScalar ty} (h : x.bv = y.bv) : x = y := by cases x; cases y; cases h; rfl
theorem Mask.of_val (h : m.val = if c then 2 ^ ty.numBits - 1 else 0) : Mask m c := by
  refine BitVec.eq_of_toNat_eq (h.trans ?_)
  split_ifs
  · exact BitVec.toNat_allOnes.symm
  · rfl
theorem Mask.val (h : Mask m c) : m.val = if c then 2 ^ ty.numBits - 1 else 0 := by
  show m.bv.toNat = _
  rw [h]; split_ifs
  · exact BitVec.toNat_allOnes
  · rfl
theorem Mask.congr (h : Mask m c) (e : c ↔ c') : Mask m c' := by
  unfold Mask at *; rw [h]; exact if_congr e rfl rfl
theorem Mask.and_right (h : Mask m c) (x : UScalar ty) : (x &&& m).val = if c then x.val else 0 := by
  show (x.bv &&& m.bv).toNat = _
  rw [h]; split_ifs
  · rw [BitVec.and_allOnes]; rfl
  · simp
theorem Mask.and_left (h : Mask m c) (x : UScalar ty) : (m &&& x).val = if c then x.val else 0 := by
  show (m.bv &&& x.bv).toNat = _
  rw [h]; split_ifs
  · rw [BitVec.allOnes_and]; rfl
  · simp
theorem Mask.not (h : Mask m c) : Mask (~~~m) (¬ c) := by
  show ~~~m.bv = _
  rw [h]; by_cases hc : c <;> simp [hc]
theorem Mask.and (h : Mask m c) (h' : Mask m' c') : Mask (m &&& m') (c ∧ c') := by
  show m.bv &&& m'.bv = _
  rw [h, h']; by_cases hc : c <;> by_cases hc' : c' <;> simp [hc, hc']
theorem Mask.xor (h : Mask m c) (h' : Mask m' c') : Mask (m ^^^ m') (¬ (c ↔ c')) := by
  show m.bv ^^^ m'.bv = _
  rw [h, h']; by_cases hc : c <;> by_cases hc' : c' <;> simp [hc, hc']
/-- The masked swap: y takes the place of x where c holds. -/
theorem Mask.swap_left (h : Mask m c) (x y : UScalar ty) : x ^^^ ((x ^^^ y) &&& m) = if c then y else x := by
  refine ueq ?_
  show x.bv ^^^ ((x.bv ^^^ y.bv) &&& m.bv) = _
  rw [h]; by_cases hc : c <;> simp [hc, ← BitVec.xor_assoc]
theorem Mask.swap_right (h : Mask m c) (x y : UScalar ty) : y ^^^ ((x ^^^ y) &&& m) = if c then x else y := by
  refine ueq ?_
  show y.bv ^^^ ((x.bv ^^^ y.bv) &&& m.bv) = _
  rw [h]; by_cases hc : c
  · simp only [hc, if_true, BitVec.and_allOnes]
    rw [BitVec.xor_comm x.bv, ← BitVec.xor_assoc]; simp
  · simp [hc]
/-- The masked choice between two words. -/
theorem Mask.choose (h : Mask m c) (x y : UScalar ty) : (x &&& ~~~m) ||| (y &&& m) = if c then y else x := by
  refine ueq ?_
  show (x.bv &&& ~~~m.bv) ||| (y.bv &&& m.bv) = _
  rw [h]; by_cases hc : c <;> simp [hc]
/-- A word under the mask, with all its bits turned where c holds. -/
theorem Mask.xor_val (h : Mask m c) (x : UScalar ty) :
    (x ^^^ m).val = if c then 2 ^ ty.numBits - 1 - x.val else x.val := by
  show (x.bv ^^^ m.bv).toNat = _
  rw [h]; split_ifs
  · rw [BitVec.xor_allOnes, BitVec.toNat_not]; rfl
  · simp
theorem size_eq : UScalar.size ty = 2 ^ ty.numBits := by simp only [UScalar.size]
theorem one_lt_pow : 1 < 2 ^ ty.numBits := Nat.one_lt_two_pow ty.numBits_nonzero
/-- Zero less a bit is a mask. -/
theorem mask_of_neg {z b : UScalar ty} (hz : z.val = 0) (hb : b.val = if c then 1 else 0) :
    Mask (UScalar.wrapping_sub z b) c := by
  have := @one_lt_pow ty
  refine Mask.of_val ?_
  rw [UScalar.wrapping_sub_val_eq, hz, hb, size_eq]
  split_ifs
  · rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · simp
/-- A bit less one is the mask of the opposite case. -/
theorem mask_of_pred {b o : UScalar ty} (hb : b.val = if c then 1 else 0) (ho : o.val = 1) :
    Mask (UScalar.wrapping_sub b o) (¬ c) := by
  have := @one_lt_pow ty
  refine Mask.of_val ?_
  rw [UScalar.wrapping_sub_val_eq, hb, ho, size_eq]
  by_cases hc : c
  · simp only [hc, if_true, not_true, if_false]
    rw [show 1 + (2 ^ ty.numBits - 1) = 2 ^ ty.numBits by omega, Nat.mod_self]
  · simp only [hc, if_false, not_false_iff, if_true, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
/-- For words below half the range, the top bit of the wrapped difference x - y says whether x < y. -/
theorem top_of_sub {x y : UScalar ty} {k : ℕ} (hk : k + 1 = ty.numBits) (hx : x.val < 2 ^ k) (hy : y.val < 2 ^ k) :
    (UScalar.wrapping_sub x y).val >>> k = if x.val < y.val then 1 else 0 := by
  rw [UScalar.wrapping_sub_val_eq, size_eq, ← hk, pow_succ, Nat.shiftRight_eq_div_pow]
  generalize 2 ^ k = p at *
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · rw [show x.val + (p * 2 - y.val) = (x.val - y.val) + p * 2 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact Nat.div_eq_of_lt (by omega)
/-- A mask of the k low bits keeps the remainder mod 2^k. -/
theorem and_low {x : UScalar ty} {k : ℕ} (h : m.val = 2 ^ k - 1) : (x &&& m).val = x.val % 2 ^ k := by
  rw [UScalar.val_and, h, Nat.and_two_pow_sub_one_eq_mod]
/-- An or of a value below 2^k with a multiple of 2^k is their sum. -/
theorem or_high {x y : UScalar ty} {k v : ℕ} (hx : x.val < 2 ^ k) (hy : y.val = v * 2 ^ k) :
    (x ||| y).val = x.val + v * 2 ^ k := by
  rw [UScalar.val_or, hy, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]
end

/-! ## Signed words -/
section
variable {ty : IScalarTy}
theorem shr_eq (x : ℤ) (k : ℕ) : x >>> k = x / 2 ^ k := by rw [Int.shiftRight_eq_div_pow]; norm_cast
/-- A shift by all bits but one spreads the sign over the word. -/
theorem shr_sign (x : IScalar ty) {k : ℕ} (hk : k + 1 = ty.numBits) : x.val >>> k = if x.val < 0 then -1 else 0 := by
  have h := x.hBounds
  rw [show ty.numBits - 1 = k by omega] at h
  have p0 : (0 : ℤ) < 2 ^ k := by positivity
  rw [shr_eq]; generalize (2 : ℤ) ^ k = p at *
  split_ifs
  · exact (Int.ediv_eq_iff_of_pos p0).2 ⟨by omega, by omega⟩
  · exact Int.ediv_eq_zero_of_lt (by omega) h.2
theorem bv_of_sign {s : IScalar ty} {c : Prop} [Decidable c] (h : s.val = if c then -1 else 0) :
    s.bv = if c then BitVec.allOnes ty.numBits else 0 := by
  refine BitVec.eq_of_toInt_eq (h.trans ?_)
  split_ifs
  · rw [BitVec.toInt_allOnes, if_pos (Nat.pos_of_ne_zero ty.numBits_nonzero)]
  · simp
/-- A spread sign keeps y or clears it. -/
theorem sign_and {s : IScalar ty} {c : Prop} [Decidable c] (h : s.val = if c then -1 else 0) (y : IScalar ty) :
    (s &&& y).val = (if c then y.val else 0) ∧ (y &&& s).val = if c then y.val else 0 := by
  show (s.bv &&& y.bv).toInt = _ ∧ (y.bv &&& s.bv).toInt = _
  rw [bv_of_sign h]; by_cases hc : c <;> simp [hc]
/-- A spread sign turns the bits of y, which gives -y - 1, or keeps them. -/
theorem sign_xor {s : IScalar ty} {c : Prop} [Decidable c] (h : s.val = if c then -1 else 0) (y : IScalar ty) :
    (y ^^^ s).val = if c then -y.val - 1 else y.val := by
  have hb := y.hBounds
  have hn := ty.numBits_nonzero
  show (y.bv ^^^ s.bv).toInt = _
  rw [bv_of_sign h]; split_ifs
  · rw [BitVec.xor_allOnes, BitVec.not_eq_neg_add, BitVec.toInt_sub, BitVec.toInt_neg, BitVec.toInt_one_of_lt (by cases ty <;> simp <;> cases System.Platform.numBits_eq <;> omega),
      Int.bmod_sub_bmod, IScalar.bv_toInt_eq]
    have e : ((2 ^ ty.numBits : ℕ) : ℤ) = 2 * 2 ^ (ty.numBits - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]; norm_cast
    exact Int.bmod_eq_of_le (by omega) (by omega)
  · simp
/-- A spread sign read as an unsigned word is a mask. -/
theorem mask_of_sign {s : IScalar ty} {c : Prop} [Decidable c] (h : s.val = if c then -1 else 0) (u : UScalarTy) :
    Mask (IScalar.hcast u s) c := by
  refine Mask.of_val ?_
  have := @one_lt_pow u
  rw [IScalar.hcast_val_eq, h]
  have e : ((2 : ℤ) ^ u.numBits) = ((2 ^ u.numBits : ℕ) : ℤ) := by norm_cast
  rw [e]; generalize 2 ^ u.numBits = p at *
  split_ifs
  · rw [show (-1 : ℤ) = ((p - 1 : ℕ) : ℤ) + (p : ℤ) * (-1) by omega, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; rfl
  · simp
/-- On a signed word of 32 bits, a mask of the k low bits keeps the remainder mod 2^k, for any sign. -/
theorem i32_and_low (x m : I32) {k : ℕ} (hk : k < 32) (h : m.val = 2 ^ k - 1) : (x &&& m).val = x.val % 2 ^ k := by
  have p0 : 0 < 2 ^ k := by positivity
  have p1 : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm : m.bv.toNat = 2 ^ k - 1 := by
    have h' : m.bv.toInt = ((2 ^ k : ℕ) : ℤ) - 1 := by rw [IScalar.bv_toInt_eq, h]; norm_cast
    have : m.bv.toNat < 2 ^ 32 := m.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h'
    split_ifs at h' <;> omega
  have ha : (x.bv &&& m.bv).toNat = x.bv.toNat % 2 ^ k := by rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hl := Nat.mod_lt x.bv.toNat p0
  show (x.bv &&& m.bv).toInt = x.bv.toInt % 2 ^ k
  have hd : (2 : ℤ) ^ k ∣ ((2 ^ 32 : ℕ) : ℤ) := by
    rw [Nat.cast_pow]; exact pow_dvd_pow (2 : ℤ) hk.le
  have e : x.bv.toInt % ((2 ^ 32 : ℕ) : ℤ) = (x.bv.toNat : ℤ) % ((2 ^ 32 : ℕ) : ℤ) := by
    rw [BitVec.toInt_eq_toNat_bmod]; exact Int.bmod_emod
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [ha]; omega), ha, ← Int.emod_emod_of_dvd _ hd, e, Int.emod_emod_of_dvd _ hd]
  push_cast; rfl
end
end Rust.Scalar
