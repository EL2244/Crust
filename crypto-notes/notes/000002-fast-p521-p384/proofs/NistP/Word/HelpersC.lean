import Isa.IR
/-!
# The helper functions in plain words

Here are the bodies of the helpers, copied by hand into
bit-vector terms, with proofs that they compute their built-in meanings; the same for the reading of 128-bit arithmetic
as arithmetic on pairs of words.
-/
namespace NistP.Word.C
open Isa

abbrev U128 := BitVec 128
def lo (x : U128) : W := x.setWidth 64
def hi (x : U128) : W := (x >>> 64).setWidth 64
def zext (x : W) : U128 := x.setWidth 128

theorem ofBool_neg (b : Bool) : (0 : W) - W.ofBool b = if b then -1 else 0 := by cases b <;> rfl

theorem is_negative_ok (x : W) : x.sshiftRight 63 = Op.eval .sar x 63 0 := rfl

theorem top_mask (y : W) : y.sshiftRight 63 = if y.getLsbD 63 then -1 else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have m : (-1 : W).getLsbD i = true := by rw [show (-1 : W) = BitVec.allOnes 64 from rfl, BitVec.getLsbD_allOnes]; simp [hi]
  have k : (y.sshiftRight 63).getLsbD i = y.getLsbD 63 := by
    rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
    by_cases e : i = 0
    · subst e; simp
    · simp [show ¬ 63 + i < 64 by omega, show ¬ 64 ≤ i by omega]
  rw [k]
  split
  · rw [m]; assumption
  · rename_i h; simpa using h

theorem top_iff (y : W) : y.getLsbD 63 = decide (2 ^ 63 ≤ y.toNat) :=
  (BitVec.msb_eq_getLsbD_last y).symm.trans (BitVec.msb_eq_decide y)

theorem is_zero_ok (x : W) : (~~~x &&& (x - 1)).sshiftRight 63 = 0 - Op.eval .eqz x 0 0 := by
  simp only [Op.eval, ofBool_neg, decide_eq_true_eq]
  rw [top_mask, BitVec.getLsbD_and, BitVec.getLsbD_not, top_iff, top_iff]
  have := x.isLt
  by_cases h : x = 0
  · subst h; rfl
  · have : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    have e : (x - 1).toNat = x.toNat - 1 := by rw [BitVec.toNat_sub]; simp; omega
    rw [ite_eq_right h, ite_eq_right]
    simp; omega

theorem is_less_ok (x y : W) : hi (zext x - zext y) = 0 - Op.eval .ltu x y 0 := by
  simp only [Op.eval, ofBool_neg, decide_eq_true_eq]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt; have := y.isLt
  split <;> simp [hi, zext, BitVec.toNat_sub, Nat.shiftRight_eq_div_pow] <;> omega

theorem choose_ok (m a b : W) : b ^^^ (m &&& (a ^^^ b)) = Op.eval (.tern 202) m a b := by
  have : ∀ k (v : W), ternBit 202 k v = if Nat.testBit 202 k then v else 0 := fun _ _ => rfl
  simp only [Op.eval, this]
  simp (decide := true) only [ite_true, ite_false]
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero,
    show (0 : W) = 0#64 from rfl]
  cases m[i] <;> cases a[i] <;> cases b[i] <;> rfl

def pair (l h : W) : U128 := (zext h <<< 64) ||| zext l

theorem pair_bit (l h : W) (i : Nat) : (pair l h).getLsbD i = if i < 64 then l.getLsbD i else h.getLsbD (i - 64) := by
  simp only [pair, zext, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i < 64
  · simp [h1, show i < 128 by omega]
  · by_cases h2 : i < 128
    · simp [h1, h2, show i - 64 < 128 by omega, BitVec.getLsbD_of_ge l i (by omega)]
    · simp [h1, h2, BitVec.getLsbD_of_ge h (i - 64) (by omega)]

theorem toNat_pair (l h : W) : (pair l h).toNat = l.toNat + 2 ^ 64 * h.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ l.isLt, BitVec.testBit_toNat, pair_bit]
  rfl

theorem pair_lo_hi (x : U128) : pair (lo x) (hi x) = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp [toNat_pair, lo, hi, Nat.shiftRight_eq_div_pow]; omega
theorem lo_pair (l h : W) : lo (pair l h) = l := by
  apply BitVec.eq_of_toNat_eq
  have := l.isLt
  simp [toNat_pair, lo]; omega
theorem hi_pair (l h : W) : hi (pair l h) = h := by
  apply BitVec.eq_of_toNat_eq
  have := l.isLt; have := h.isLt
  simp [toNat_pair, hi, Nat.shiftRight_eq_div_pow]; omega
theorem zext_ok (a : W) : zext a = pair a 0 := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp [toNat_pair, zext]; omega
theorem sext_ok (a : W) : a.signExtend 128 = pair a (Op.eval .sar a 63 0) := by
  show _ = pair a (a.sshiftRight 63)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [pair_bit, BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight]
  by_cases c : i < 64
  · simp [c, hi]
  · by_cases e : i = 64
    · subst e; simp [BitVec.msb_eq_getLsbD_last]
    · simp [c, hi, show ¬ 64 ≤ i - 64 by omega, show ¬ 63 + (i - 64) < 64 by omega]

theorem shrd_ok {n : Nat} (h0 : 0 < n) (h1 : n < 64) (l h : W) : lo (pair l h >>> n) = (l >>> n ||| h <<< (64 - n)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lo, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, pair_bit, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases c : n + i < 64
  · simp [c, show i < 64 - n by omega]
  · simp [c, show ¬ i < 64 - n by omega, BitVec.getLsbD_of_ge l (n + i) (by omega), show i - (64 - n) = n + i - 64 by omega]

theorem shr128_low {n : Nat} (h0 : 0 < n) (h1 : n < 64) (l h : W) : pair l h >>> n = pair (l >>> n ||| h <<< (64 - n)) (h >>> n) := by
  rw [← shrd_ok h0 h1]
  refine (pair_lo_hi _).symm.trans (congrArg _ (BitVec.eq_of_getLsbD_eq fun i hi => ?_))
  simp only [C.hi, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, pair_bit, hi, decide_true, Bool.true_and,
    show ¬ n + (64 + i) < 64 by omega, ite_false, show n + (64 + i) - 64 = n + i by omega]

theorem shr128_high {n : Nat} (h0 : 64 ≤ n) (l h : W) : pair l h >>> n = pair (h >>> (n - 64)) 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_ushiftRight, pair_bit, show ¬ n + i < 64 by omega, ite_false]
  split
  · congr 1; omega
  · simp [BitVec.getLsbD_of_ge h (n + i - 64) (by omega)]

theorem shl128_low {n : Nat} (h0 : 0 < n) (h1 : n < 64) (l h : W) : pair l h <<< n = pair (l <<< n) (l >>> (64 - n) ||| h <<< (64 - (64 - n))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, pair_bit, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases c : i < 64
  · simp [c, show i - n < 64 by omega]
  · by_cases d : i - n < 64
    · simp [c, d, show ¬ i < n by omega, show i - 64 < 64 - (64 - n) by omega, show 64 - n + (i - 64) = i - n by omega]
    · simp [c, d, show ¬ i < n by omega, show ¬ i - 64 < 64 - (64 - n) by omega, show i - 64 < 64 by omega,
        BitVec.getLsbD_of_ge l (64 - n + (i - 64)) (by omega), show i - 64 - (64 - (64 - n)) = i - n - 64 by omega]

theorem shl128_high {n : Nat} (h0 : 64 ≤ n) (l h : W) : pair l h <<< n = pair 0 (l <<< (n - 64)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, pair_bit, hi, decide_true, Bool.true_and]
  by_cases c : i < 64
  · simp [c, show i < n by omega]
  · by_cases d : i < n
    · simp [c, d, show i - 64 < n - 64 by omega]
    · simp [c, d, show i - n < 64 by omega, show ¬ i - 64 < n - 64 by omega, show i - 64 < 64 by omega,
        show i - 64 - (n - 64) = i - n by omega]

theorem msb_pair (l h : W) : (pair l h).msb = h.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, pair_bit]; rfl

theorem sar128_low {n : Nat} (h0 : 0 < n) (h1 : n < 64) (l h : W) :
    (pair l h).sshiftRight n = pair (l >>> n ||| h <<< (64 - n)) (h.sshiftRight n) := by
  rw [← shrd_ok h0 h1]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, pair_bit, msb_pair, lo, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases c : i < 64
  · simp [c, show ¬ 128 ≤ i by omega, show n + i < 128 by omega]
  · by_cases d : n + i < 128
    · simp [c, d, show ¬ 128 ≤ i by omega, show ¬ 64 ≤ i - 64 by omega, show ¬ n + i < 64 by omega,
        show n + (i - 64) < 64 by omega, show n + i - 64 = n + (i - 64) by omega]
    · simp [c, d, show ¬ 128 ≤ i by omega, show ¬ 64 ≤ i - 64 by omega, show ¬ n + (i - 64) < 64 by omega]

theorem sar128_high {n : Nat} (h0 : 64 ≤ n) (l h : W) :
    (pair l h).sshiftRight n = pair (h.sshiftRight (n - 64)) (h.sshiftRight 63) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, pair_bit, msb_pair]
  by_cases c : i < 64
  · by_cases d : n + i < 128
    · simp [c, d, show ¬ 128 ≤ i by omega, show ¬ 64 ≤ i by omega, show ¬ n + i < 64 by omega,
        show n - 64 + i < 64 by omega, show n + i - 64 = n - 64 + i by omega]
    · simp [c, d, show ¬ 128 ≤ i by omega, show ¬ 64 ≤ i by omega, show ¬ n - 64 + i < 64 by omega]
  · by_cases e : i = 64
    · subst e; simp [show ¬ n + 64 < 128 by omega, BitVec.msb_eq_getLsbD_last]
    · simp [c, show ¬ n + i < 128 by omega, show ¬ 128 ≤ i by omega, show ¬ 64 ≤ i - 64 by omega,
        show ¬ 63 + (i - 64) < 64 by omega]

theorem bit_mask_ok (x : W) (i : Fin 64) :
    (if i.1 ≠ 0 then (x <<< (63 - i.1)).sshiftRight 63 else 0 - (x &&& 1)) = 0 - Op.eval (.ext i.1 1) x 0 0 := by
  have e : Op.eval (.ext i.1 1) x 0 0 = (x >>> i.1) &&& 1 := by
    apply BitVec.eq_of_toNat_eq
    have := Nat.mod_lt (x.toNat >>> i.1) (show 0 < 2 by omega)
    simp [Op.eval, W.ext, Nat.and_one_is_mod]; omega
  have b : (x >>> i.1) &&& 1 = W.ofBool (x.getLsbD i.1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.getLsbD, Nat.testBit, Nat.one_and_eq_mod_two]
    rw [show (1 : W).toNat = 1 from rfl, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (x.toNat >>> i.1) with k | k <;> simp [k, W.ofBool]
  have hi := i.2
  rw [e]
  split
  · rw [b, ofBool_neg, top_mask, BitVec.getLsbD_shiftLeft]
    simp [show 63 - (63 - i.1) = i.1 by omega]
  · rw [show i.1 = 0 by omega, BitVec.ushiftRight_zero]

theorem mulw_ok (a b : W) : zext a * zext b = pair (Op.eval .mul a b 0) (Op.eval .umulh a b 0) := by
  apply BitVec.eq_of_toNat_eq
  have : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' a.isLt b.isLt
  have ha := a.isLt; have hb := b.isLt
  simp only [toNat_pair, Op.eval, zext, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 128 by omega), Nat.mod_eq_of_lt (show b.toNat < 2 ^ 128 by omega)]
  omega

theorem smulw_ok (a b : W) : a.signExtend 128 * b.signExtend 128 = pair (Op.eval .mul a b 0) (Op.eval .smulh a b 0) := by
  have e : a.signExtend 128 * b.signExtend 128 = BitVec.ofInt 128 (a.toInt * b.toInt) := by
    rw [BitVec.ofInt_mul]; rfl
  have m : a * b = BitVec.ofInt 64 (a.toInt * b.toInt) := by simp [BitVec.ofInt_mul]
  rw [e, Op.eval, Op.eval, m]
  apply BitVec.eq_of_toNat_eq
  simp only [toNat_pair, BitVec.toNat_ofInt]
  generalize a.toInt * b.toInt = t
  omega

theorem add128_ok (a b c d : W) :
    pair a b + pair c d = pair (Op.eval .add a c 0) (Op.eval .adc b d (Op.eval (.carry 64) a c 0)) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  simp only [toNat_pair, Op.eval, W.ofBool, BitVec.toNat_add]
  split <;> simp at * <;> omega

theorem sub128_ok (a b c d : W) :
    pair a b - pair c d = pair (Op.eval .sub a c 0) (Op.eval .sbb b d (Op.eval (.borrow 64) a c 0)) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  simp only [toNat_pair, Op.eval, W.ofBool, BitVec.toNat_sub]
  split <;> simp at * <;> omega

/-- `addc` and `subb` in their plain form, for a carry that is 0 or 1. -/
theorem addc_ok (a b c : W) (h : c ≤ 1) :
    zext a + zext b + zext c = pair (Op.eval .adc a b c) (Op.eval (.carry 64) a b c) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt; have := b.isLt
  have hc : c = 0 ∨ c = 1 := by bv_omega
  simp only [toNat_pair, Op.eval, W.ofBool, BitVec.toNat_add, zext, BitVec.toNat_setWidth]
  rcases hc with rfl | rfl <;> split <;> simp at * <;> omega

theorem subb_ok (a b c : W) (h : c ≤ 1) : lo (zext a - zext b - zext c) = Op.eval .sbb a b c ∧
    hi (zext a - zext b - zext c) &&& 1 = Op.eval (.borrow 64) a b c := by
  have hc : c = 0 ∨ c = 1 := by bv_omega
  have e : Op.eval (.borrow 64) a b c = if zext a < zext b + zext c then 1 else 0 := by
    have := a.isLt; have := b.isLt
    simp only [Op.eval, W.ofBool, BitVec.lt_def, BitVec.toNat_add, zext, BitVec.toNat_setWidth]
    rcases hc with rfl | rfl <;> simp <;> congr 1 <;> apply propext <;> omega
  rw [e]
  constructor
  · apply BitVec.eq_of_toNat_eq
    have := a.isLt; have := b.isLt
    rcases hc with rfl | rfl <;> simp [Op.eval, lo, zext, BitVec.toNat_sub] <;> omega
  · apply BitVec.eq_of_toNat_eq
    have := a.isLt; have := b.isLt
    rw [BitVec.toNat_and, show (1 : W).toNat = 1 from rfl, Nat.and_one_is_mod]
    rcases hc with rfl | rfl <;> split <;> rename_i k <;>
      simp [hi, zext, BitVec.toNat_sub, BitVec.lt_def, BitVec.toNat_add, Nat.shiftRight_eq_div_pow] at k ⊢ <;> omega

/-- The forms for `b = 0`: the carry by a comparison. -/
theorem addc_zero (a c : W) (h : c ≤ 1) :
    a + c = Op.eval .adc a 0 c ∧ W.ofBool (a + c < a) = Op.eval (.carry 64) a 0 c := by
  have hc : c = 0 ∨ c = 1 := by bv_omega
  have := a.isLt
  rcases hc with rfl | rfl <;> refine ⟨by simp [Op.eval], congrArg W.ofBool (decide_eq_decide.2 ?_)⟩ <;>
    simp [BitVec.lt_def, BitVec.toNat_add] <;> omega

theorem subb_zero (a c : W) (h : c ≤ 1) :
    a - c = Op.eval .sbb a 0 c ∧ W.ofBool (a < a - c) = Op.eval (.borrow 64) a 0 c := by
  have hc : c = 0 ∨ c = 1 := by bv_omega
  have := a.isLt
  rcases hc with rfl | rfl <;> simp [Op.eval, BitVec.lt_def, BitVec.toNat_sub] <;> congr 2 <;> apply propext <;> omega

/-- The forms by `__builtin_add_overflow` and `__builtin_sub_overflow`, for no incoming carry and for `b = 0`. -/
theorem overflow_ok (a b c : W) (h : c ≤ 1) :
    (a + b = Op.eval .adc a b 0 ∧ W.ofBool (a.uaddOverflow b) = Op.eval (.carry 64) a b 0) ∧
    W.ofBool (a.uaddOverflow c) = Op.eval (.carry 64) a 0 c ∧
    (a - b = Op.eval .sbb a b 0 ∧ W.ofBool (a.usubOverflow b) = Op.eval (.borrow 64) a b 0) ∧
    W.ofBool (a.usubOverflow c) = Op.eval (.borrow 64) a 0 c := by
  have hc : c = 0 ∨ c = 1 := by bv_omega
  have := a.isLt; have := b.isLt
  rcases hc with rfl | rfl <;> simp [Op.eval, BitVec.uaddOverflow, BitVec.usubOverflow, Nat.mod_eq_of_lt, *]

/-- `AddWithCarry` of the Arm manual on `n` bits: the result and the flag C. -/
def addWithCarry {n : Nat} (x y : BitVec n) (c : Bool) : BitVec n × Bool :=
  (.ofNat n (x.toNat + y.toNat + c.toNat), decide (2 ^ n ≤ x.toNat + y.toNat + c.toNat))

/-- `cmp wc, #1` and `adcs`; `cmp wzr, wc` and `sbcs`, whose borrow is the flag C cleared. -/
theorem arm_ok (a b c : W) (h : c ≤ 1) :
    (let r := addWithCarry a b (addWithCarry (c.setWidth 32) (~~~1) true).2
     r.1 = Op.eval .adc a b c ∧ W.ofBool r.2 = Op.eval (.carry 64) a b c) ∧
    (let r := addWithCarry a (~~~b) (addWithCarry 0 (~~~c.setWidth 32) true).2
     r.1 = Op.eval .sbb a b c ∧ W.ofBool (!r.2) = Op.eval (.borrow 64) a b c) := by
  have hc : c = 0 ∨ c = 1 := by bv_omega
  have := a.isLt; have := b.isLt
  have f : (addWithCarry ((0 : W).setWidth 32) (~~~1) true).2 = false ∧ (addWithCarry ((1 : W).setWidth 32) (~~~1) true).2 = true ∧
      (addWithCarry 0 (~~~(0 : W).setWidth 32) true).2 = true ∧ (addWithCarry 0 (~~~(1 : W).setWidth 32) true).2 = false := by decide
  rcases hc with rfl | rfl <;> simp only [f] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    first
    | (apply BitVec.eq_of_toNat_eq; simp [addWithCarry, Op.eval, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not]; omega)
    | (apply BitVec.eq_of_toNat_eq; simp [addWithCarry, Op.eval, BitVec.toNat_add, BitVec.toNat_not]; done)
    | (refine congrArg W.ofBool ?_; simp [addWithCarry, BitVec.toNat_not]; omega)
    | (refine congrArg W.ofBool ?_; rw [Bool.eq_iff_iff]; simp [addWithCarry, BitVec.toNat_not]; omega)
    | (refine congrArg W.ofBool ?_; simp [addWithCarry, BitVec.toNat_not, Nat.mod_eq_of_lt, *]; done)

/-- `adds` and `subs`, for no incoming carry. -/
theorem arm_first (a b : W) :
    ((addWithCarry a b false).1 = Op.eval .adc a b 0 ∧ W.ofBool (addWithCarry a b false).2 = Op.eval (.carry 64) a b 0) ∧
    (addWithCarry a (~~~b) true).1 = Op.eval .sbb a b 0 ∧ W.ofBool (!(addWithCarry a (~~~b) true).2) = Op.eval (.borrow 64) a b 0 :=
  arm_ok a b 0 (by decide)

/-- `add128` and `sub128` by `addc` and `subb`, and `mac`. -/
theorem by_words (s t : U128) (a b : W) :
    pair (Op.eval .adc (lo s) (lo t) 0) (Op.eval .adc (hi s) (hi t) (Op.eval (.carry 64) (lo s) (lo t) 0)) = s + t ∧
    pair (Op.eval .sbb (lo s) (lo t) 0) (Op.eval .sbb (hi s) (hi t) (Op.eval (.borrow 64) (lo s) (lo t) 0)) = s - t ∧
    s + zext a * zext b = pair (Op.eval .add (lo s) (Op.eval .mul a b 0) 0)
      (Op.eval .adc (hi s) (Op.eval .umulh a b 0) (Op.eval (.carry 64) (lo s) (Op.eval .mul a b 0) 0)) := by
  refine ⟨?_, ?_, by rw [← add128_ok, pair_lo_hi, mulw_ok]⟩
  · conv => rhs; rw [← pair_lo_hi s, ← pair_lo_hi t, add128_ok]
    simp [Op.eval]
  · conv => rhs; rw [← pair_lo_hi s, ← pair_lo_hi t, sub128_ok]
    simp [Op.eval]

/-- The union `halves` on a processor that stores the low word first. -/
theorem halves_ok (l h : W) : h ++ l = pair l h := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [pair_bit, BitVec.getLsbD_append]

/-- Shifts of 128 bits by `s` places, `0 < s < 64` and `64 ≤ s < 128`. -/
theorem shifts_ok (l h : W) (s : U128) (t : W) (e : s = zext t) :
    (0 < t ∧ t < 64 → pair l h <<< s = pair (l <<< t) (l >>> (64 - t) ||| h <<< t) ∧
      pair l h >>> s = pair (l >>> t ||| h <<< (64 - t)) (h >>> t) ∧
      (pair l h).sshiftRight' s = pair (l >>> t ||| h <<< (64 - t)) (h.sshiftRight' t)) ∧
    (64 ≤ t ∧ t < 128 → pair l h <<< s = pair 0 (l <<< (t - 64)) ∧ pair l h >>> s = pair (h >>> (t - 64)) 0 ∧
      (pair l h).sshiftRight' s = pair (h.sshiftRight' (t - 64)) (h.sshiftRight 63)) := by
  subst e
  have := t.isLt
  have z : (zext t).toNat = t.toNat := by simp [zext]; omega
  simp only [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.sshiftRight_eq', z, BitVec.lt_def, BitVec.le_def,
    show (0 : W).toNat = 0 from rfl, show (64 : W).toNat = 64 from rfl, show (128 : W).toNat = 128 from rfl]
  refine ⟨fun ⟨h0, h1⟩ => ?_, fun ⟨h0, h1⟩ => ?_⟩
  · rw [show ((64 : W) - t).toNat = 64 - t.toNat by simp [BitVec.toNat_sub]; omega]
    refine ⟨?_, shr128_low h0 h1 l h, sar128_low h0 h1 l h⟩
    rw [shl128_low h0 h1, show 64 - (64 - t.toNat) = t.toNat by omega]
  · rw [show (t - 64).toNat = t.toNat - 64 by simp [BitVec.toNat_sub]; omega]
    exact ⟨shl128_high h0 l h, shr128_high h0 l h, sar128_high h0 l h⟩

/-- One result word of `lookup`: the masked sum over the rows from `j` on is the selected row. -/
theorem lookup_ok (x : W) : ∀ (rows : List W) (j : Nat) (d : W), j + rows.length ≤ 2 ^ 64 →
    (rows.zipIdx j).foldl (fun d p => d ||| (p.1 &&& (0 - Op.eval .eqz (x ^^^ BitVec.ofNat 64 p.2) 0 0))) d =
      d ||| (if j ≤ x.toNat then rows.getD (x.toNat - j) 0 else 0)
  | [], _, d, _ => by simp
  | r :: rows, j, d, h => by
    simp only [List.length_cons] at h
    have ej : (x ^^^ BitVec.ofNat 64 j = 0) ↔ x.toNat = j := by
      rw [show (0 : W) = 0#64 from rfl, BitVec.xor_eq_zero_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [List.zipIdx_cons, List.foldl_cons, lookup_ok x rows (j + 1) _ (by omega)]
    simp only [Op.eval, ofBool_neg, decide_eq_true_eq, ej]
    by_cases e : x.toNat = j
    · have : r &&& (-1 : W) = r := BitVec.and_allOnes
      rw [ite_eq_left e, this, ite_eq_right (by omega), ite_eq_left (by omega), e]
      simp
    · by_cases l : j + 1 ≤ x.toNat
      · have : x.toNat - j = x.toNat - (j + 1) + 1 := by omega
        simp [e, l, this, show j ≤ x.toNat by omega]
      · simp [e, l, show ¬ j ≤ x.toNat by omega]

theorem load_be64_loop (σ : Nat → W) : catEval σ ((List.range 8).reverse.map fun i => ⟨.n i, 0, 8⟩) =
    (List.range 8).foldl (fun (x : W) i => x <<< 8 ||| (σ i &&& 255)) 0 := by
  have b : ∀ i, (σ i).toNat % 2 ^ 8 = (σ i &&& 255).toNat := fun i => by
    rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod _ 8).symm
  have s : ∀ x y : W, (x <<< 8 ||| (y &&& 255)) = x * 256 + (y &&& 255) := by
    intro x y
    apply BitVec.eq_of_toNat_eq
    have k : (y &&& 255).toNat < 2 ^ 8 := by rw [BitVec.toNat_and]; exact Nat.and_lt_two_pow _ (by decide)
    have m : x.toNat <<< 8 % 2 ^ 64 = (x.toNat % 2 ^ 56) <<< 8 := by simp only [Nat.shiftLeft_eq]; omega
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, m, ← Nat.shiftLeft_add_eq_or_of_lt k, BitVec.toNat_add, BitVec.toNat_mul,
      show (256 : W).toNat = 256 from rfl, Nat.shiftLeft_eq]
    omega
  have l : ∀ i, (σ i &&& 255).toNat < 256 := fun i => by rw [← b]; omega
  apply BitVec.eq_of_toNat_eq
  have := l 0; have := l 1; have := l 2; have := l 3; have := l 4; have := l 5; have := l 6; have := l 7
  simp only [List.range, List.range.loop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map,
    catEval, catNat, Atom.eval, Nat.shiftRight_zero, b, List.foldl, s, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp only [show (256 : W).toNat = 256 from rfl, show (0 : W).toNat = 0 from rfl]
  omega

theorem load_be64_ok (σ : Nat → W) (p : Nat → W) (h : ∀ i, p i = σ i &&& 255) :
    catEval σ ((List.range 8).reverse.map fun i => ⟨.n i, 0, 8⟩) =
      p 0 <<< 56 ||| p 1 <<< 48 ||| p 2 <<< 40 ||| p 3 <<< 32 ||| p 4 <<< 24 ||| p 5 <<< 16 ||| p 6 <<< 8 ||| p 7 := by
  rw [load_be64_loop]
  simp only [List.range, List.range.loop, List.foldl, ← h, BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add, Nat.reduceAdd]
  simp

end NistP.Word.C
