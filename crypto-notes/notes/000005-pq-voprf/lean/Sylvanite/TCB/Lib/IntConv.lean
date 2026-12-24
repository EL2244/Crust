import Sylvanite.TCB.Lib.IntMethods
/-! Conversions between integer types and to bytes do what TCB/Lib/Rust says. -/
open Aeneas Aeneas.Std Result Rust core.convert

namespace Lib
variable {t : UScalarTy} {u : IScalarTy}

/-- From between integer types keeps the value. -/
theorem from_unsigned :
    (∀ x, uval (num.FromUsizeU8.from x) = uval x ∧ FromUsizeU8.from x = ok (num.FromUsizeU8.from x)) ∧
    (∀ x, uval (num.FromUsizeU16.from x) = uval x ∧ FromUsizeU16.from x = ok (num.FromUsizeU16.from x)) ∧
    (∀ x, uval (num.FromUsizeUsize.from x) = uval x ∧ FromUsizeUsize.from x = ok (num.FromUsizeUsize.from x)) ∧
    (∀ x, uval (num.FromU8U8.from x) = uval x ∧ FromU8U8.from x = ok (num.FromU8U8.from x)) ∧
    (∀ x, uval (num.FromU16U8.from x) = uval x ∧ FromU16U8.from x = ok (num.FromU16U8.from x)) ∧
    (∀ x, uval (num.FromU16U16.from x) = uval x ∧ FromU16U16.from x = ok (num.FromU16U16.from x)) ∧
    (∀ x, uval (num.FromU32U8.from x) = uval x ∧ FromU32U8.from x = ok (num.FromU32U8.from x)) ∧
    (∀ x, uval (num.FromU32U16.from x) = uval x ∧ FromU32U16.from x = ok (num.FromU32U16.from x)) ∧
    (∀ x, uval (num.FromU32U32.from x) = uval x ∧ FromU32U32.from x = ok (num.FromU32U32.from x)) ∧
    (∀ x, uval (num.FromU64U8.from x) = uval x ∧ FromU64U8.from x = ok (num.FromU64U8.from x)) ∧
    (∀ x, uval (num.FromU64U16.from x) = uval x ∧ FromU64U16.from x = ok (num.FromU64U16.from x)) ∧
    (∀ x, uval (num.FromU64U32.from x) = uval x ∧ FromU64U32.from x = ok (num.FromU64U32.from x)) ∧
    (∀ x, uval (num.FromU64U64.from x) = uval x ∧ FromU64U64.from x = ok (num.FromU64U64.from x)) ∧
    (∀ x, uval (num.FromU128U8.from x) = uval x ∧ FromU128U8.from x = ok (num.FromU128U8.from x)) ∧
    (∀ x, uval (num.FromU128U16.from x) = uval x ∧ FromU128U16.from x = ok (num.FromU128U16.from x)) ∧
    (∀ x, uval (num.FromU128U32.from x) = uval x ∧ FromU128U32.from x = ok (num.FromU128U32.from x)) ∧
    (∀ x, uval (num.FromU128U64.from x) = uval x ∧ FromU128U64.from x = ok (num.FromU128U64.from x)) ∧
    (∀ x, uval (num.FromU128U128.from x) = uval x ∧ FromU128U128.from x = ok (num.FromU128U128.from x)) := by
  and_intros <;> exact fun _ => ⟨by simp [uval], rfl⟩
theorem from_signed :
    (∀ x, (num.FromIsizeI8.from x).val = x.val ∧ FromIsizeI8.from x = ok (num.FromIsizeI8.from x)) ∧
    (∀ x, (num.FromIsizeI16.from x).val = x.val ∧ FromIsizeI16.from x = ok (num.FromIsizeI16.from x)) ∧
    (∀ x, (num.FromIsizeIsize.from x).val = x.val ∧ FromIsizeIsize.from x = ok (num.FromIsizeIsize.from x)) ∧
    (∀ x, (num.FromI8I8.from x).val = x.val ∧ FromI8I8.from x = ok (num.FromI8I8.from x)) ∧
    (∀ x, (num.FromI16I8.from x).val = x.val ∧ FromI16I8.from x = ok (num.FromI16I8.from x)) ∧
    (∀ x, (num.FromI16I16.from x).val = x.val ∧ FromI16I16.from x = ok (num.FromI16I16.from x)) ∧
    (∀ x, (num.FromI32I8.from x).val = x.val ∧ FromI32I8.from x = ok (num.FromI32I8.from x)) ∧
    (∀ x, (num.FromI32I16.from x).val = x.val ∧ FromI32I16.from x = ok (num.FromI32I16.from x)) ∧
    (∀ x, (num.FromI32I32.from x).val = x.val ∧ FromI32I32.from x = ok (num.FromI32I32.from x)) ∧
    (∀ x, (num.FromI64I8.from x).val = x.val ∧ FromI64I8.from x = ok (num.FromI64I8.from x)) ∧
    (∀ x, (num.FromI64I16.from x).val = x.val ∧ FromI64I16.from x = ok (num.FromI64I16.from x)) ∧
    (∀ x, (num.FromI64I32.from x).val = x.val ∧ FromI64I32.from x = ok (num.FromI64I32.from x)) ∧
    (∀ x, (num.FromI64I64.from x).val = x.val ∧ FromI64I64.from x = ok (num.FromI64I64.from x)) ∧
    (∀ x, (num.FromI128I8.from x).val = x.val ∧ FromI128I8.from x = ok (num.FromI128I8.from x)) ∧
    (∀ x, (num.FromI128I16.from x).val = x.val ∧ FromI128I16.from x = ok (num.FromI128I16.from x)) ∧
    (∀ x, (num.FromI128I32.from x).val = x.val ∧ FromI128I32.from x = ok (num.FromI128I32.from x)) ∧
    (∀ x, (num.FromI128I64.from x).val = x.val ∧ FromI128I64.from x = ok (num.FromI128I64.from x)) ∧
    (∀ x, (num.FromI128I128.from x).val = x.val ∧ FromI128I128.from x = ok (num.FromI128I128.from x)) := by
  and_intros <;> exact fun _ => ⟨by simp, rfl⟩
theorem from_bool (b : Bool) :
    uval (num.FromU8Bool.from b) = (if b then 1 else 0) ∧
    uval (num.FromU16Bool.from b) = (if b then 1 else 0) ∧
    uval (num.FromU32Bool.from b) = (if b then 1 else 0) ∧
    uval (num.FromU64Bool.from b) = (if b then 1 else 0) ∧
    uval (num.FromU128Bool.from b) = (if b then 1 else 0) ∧
    uval (num.FromUsizeBool.from b) = (if b then 1 else 0) ∧
    (num.FromI8Bool.from b).val = (if b then 1 else 0) ∧
    (num.FromI16Bool.from b).val = (if b then 1 else 0) ∧
    (num.FromI32Bool.from b).val = (if b then 1 else 0) ∧
    (num.FromI64Bool.from b).val = (if b then 1 else 0) ∧
    (num.FromI128Bool.from b).val = (if b then 1 else 0) ∧
    (num.FromIsizeBool.from b).val = (if b then 1 else 0) := by
  cases b <;> and_intros <;> first | rfl | exact uliteral _ (by decide) | exact iliteral _ (by decide)

/-- cast_signed and cast_unsigned are `as` casts. -/
theorem cast_sign :
    (∀ x, core.num.U8.cast_signed x = ok (UScalar.hcast .I8 x)) ∧ (∀ x, core.num.I8.cast_unsigned x = ok (IScalar.hcast .U8 x)) ∧
    (∀ x, core.num.U16.cast_signed x = ok (UScalar.hcast .I16 x)) ∧ (∀ x, core.num.I16.cast_unsigned x = ok (IScalar.hcast .U16 x)) ∧
    (∀ x, core.num.U32.cast_signed x = ok (UScalar.hcast .I32 x)) ∧ (∀ x, core.num.I32.cast_unsigned x = ok (IScalar.hcast .U32 x)) ∧
    (∀ x, core.num.U64.cast_signed x = ok (UScalar.hcast .I64 x)) ∧ (∀ x, core.num.I64.cast_unsigned x = ok (IScalar.hcast .U64 x)) ∧
    (∀ x, core.num.U128.cast_signed x = ok (UScalar.hcast .I128 x)) ∧ (∀ x, core.num.I128.cast_unsigned x = ok (IScalar.hcast .U128 x)) ∧
    (∀ x, core.num.Usize.cast_signed x = ok (UScalar.hcast .Isize x)) ∧ (∀ x, core.num.Isize.cast_unsigned x = ok (IScalar.hcast .Usize x)) := by
  and_intros <;> intro x <;> refine congrArg ok ?_ <;>
    first | exact congrArg _ (BitVec.setWidth_eq _).symm | exact congrArg _ (BitVec.signExtend_eq _).symm

theorem takeWhile_range (p : Nat → Bool) (k : Nat) : ∀ n, k ≤ n → (∀ i, k ≤ i → i < n → p i) → (∀ i, i + 1 = k → ¬ p i) →
    ((List.range n).reverse.takeWhile p).length = n - k
  | 0, _, _, _ => by simp
  | n + 1, h, a, b => by
    rw [List.range_succ, List.reverse_append]
    by_cases e : n + 1 = k
    · simp [b n e, e]
    · have := takeWhile_range p k n (by omega) (fun i x y => a i x (by omega)) b
      simp [a n (by omega) (by omega), this]; omega
theorem clz_bits {w : Nat} (x : BitVec w) :
    ((List.range w).reverse.takeWhile fun i => !x.getLsbD i).length = BitVec.leadingZeros x := by
  unfold BitVec.leadingZeros
  split
  · next h => subst h; exact takeWhile_range _ 0 w (by omega) (by simp) (by simp)
  · next h =>
    have h0 : x.toNat ≠ 0 := fun c => h (BitVec.eq_of_toNat_eq c)
    have l : Nat.log 2 x.toNat < w := Nat.log_lt_of_lt_pow h0 x.isLt
    have hi := Nat.lt_pow_succ_log_self (b := 2) (by omega) x.toNat
    have lo := Nat.pow_log_le_self 2 h0
    rw [takeWhile_range _ (Nat.log 2 x.toNat + 1) w l]
    · omega
    · intro i a _
      simp [BitVec.getLsbD, Nat.testBit_lt_two_pow (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) a))]
    · intro i e
      obtain rfl : i = Nat.log 2 x.toNat := by omega
      simp [BitVec.getLsbD, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt lo hi]
theorem clz_le {w : Nat} (x : BitVec w) : BitVec.leadingZeros x ≤ w := by
  unfold BitVec.leadingZeros; split <;> omega
theorem clz_cast {w : Nat} (x : BitVec w) (h : w ≤ 128) :
    uval (⟨BitVec.leadingZeros x⟩ : U32) = BitVec.leadingZeros x := by
  have := clz_le x
  show ((BitVec.ofNat 32 _).toNat : Int) = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
theorem uclz (x : UScalar t) : (uty t).leadingZeros (uval x) = BitVec.leadingZeros x.bv := by
  simp only [Ty.leadingZeros, ubit]; exact clz_bits _
theorem iclz (x : IScalar u) : (ity u).leadingZeros x.val = BitVec.leadingZeros x.bv := by
  have c (p q : Nat → Bool) (l : List Nat) (h : ∀ i ∈ l, p i = q i) : l.takeWhile p = l.takeWhile q := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.takeWhile_cons, h a (by simp), ih fun i m => h i (by simp [m])]
  rw [← clz_bits]
  exact congrArg _ (c _ _ _ fun i h => by rw [ibit _ (by simpa [ity] using h)])
theorem leading_zeros :
    (∀ x, uval (core.num.U8.leading_zeros x) = (uty .U8).leadingZeros (uval x)) ∧
    (∀ x, uval (core.num.U16.leading_zeros x) = (uty .U16).leadingZeros (uval x)) ∧
    (∀ x, uval (core.num.U32.leading_zeros x) = (uty .U32).leadingZeros (uval x)) ∧
    (∀ x, uval (core.num.U64.leading_zeros x) = (uty .U64).leadingZeros (uval x)) ∧
    (∀ x, uval (core.num.U128.leading_zeros x) = (uty .U128).leadingZeros (uval x)) ∧
    (∀ x, uval (core.num.Usize.leading_zeros x) = (uty .Usize).leadingZeros (uval x)) ∧
    (∀ x, uval (core.num.I8.leading_zeros x) = (ity .I8).leadingZeros x.val) ∧
    (∀ x, uval (core.num.I16.leading_zeros x) = (ity .I16).leadingZeros x.val) ∧
    (∀ x, uval (core.num.I32.leading_zeros x) = (ity .I32).leadingZeros x.val) ∧
    (∀ x, uval (core.num.I64.leading_zeros x) = (ity .I64).leadingZeros x.val) ∧
    (∀ x, uval (core.num.I128.leading_zeros x) = (ity .I128).leadingZeros x.val) ∧
    (∀ x, uval (core.num.Isize.leading_zeros x) = (ity .Isize).leadingZeros x.val) := by
  have := System.Platform.numBits_eq
  and_intros <;> intro x <;> simp only [uclz, iclz] <;> exact clz_cast _ (by first | decide | (show System.Platform.numBits ≤ _; omega))

theorem toLE (n : Nat) : ∀ b : BitVec (8 * n),
    b.toLEBytes.map (fun c => (c.toNat : Int)) = (List.range n).map fun i => (b.toNat : Int) / 256 ^ i % 256 := by
  induction n with
  | zero => intro b; simp [BitVec.toLEBytes]
  | succ n ih =>
    intro b
    have := ih ((b >>> 8).setWidth (8 * n))
    rw [BitVec.toLEBytes, if_pos (by omega), List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map]
    have e : ((b >>> 8).setWidth (8 * n)).toNat = b.toNat / 256 := by
      have := b.isLt
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
      have p : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by rw [Nat.mul_succ, pow_add]; rfl
      omega
    congr 1
    · simp
    · refine this.trans (List.map_congr_left fun i _ => ?_)
      rw [e]; push_cast
      rw [Int.ediv_ediv_of_nonneg (by omega), Function.comp, pow_succ']
theorem fromLE (l : List Byte) :
    ((BitVec.fromLEBytes l).toNat : Int) = (l.map fun c => (c.toNat : Int)).foldr (fun b r => b + 256 * r) 0 := by
  induction l with
  | nil => simp [BitVec.fromLEBytes]
  | cons b l ih =>
    have h1 := b.isLt
    have h2 := (BitVec.fromLEBytes l).isLt
    have p : 2 ^ (8 * (l.length + 1)) = 2 ^ (8 * l.length) * 256 := by rw [Nat.mul_succ, pow_add]; rfl
    rw [List.map_cons, List.foldr_cons, ← ih, BitVec.fromLEBytes]
    simp only [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, List.length_cons, p]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (a := (BitVec.fromLEBytes l).toNat) (by omega),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq]
    push_cast; ring
/-- to_be_bytes and from_be_bytes have the bytes in the other order. -/
theorem to_bytes :
    (∀ x, (core.num.U8.to_le_bytes x).val.map uval = (uty .U8).leBytes (uval x) ∧
      (core.num.U8.to_be_bytes x).val.map uval = ((uty .U8).leBytes (uval x)).reverse) ∧
    (∀ x, (core.num.U16.to_le_bytes x).val.map uval = (uty .U16).leBytes (uval x) ∧
      (core.num.U16.to_be_bytes x).val.map uval = ((uty .U16).leBytes (uval x)).reverse) ∧
    (∀ x, (core.num.U32.to_le_bytes x).val.map uval = (uty .U32).leBytes (uval x) ∧
      (core.num.U32.to_be_bytes x).val.map uval = ((uty .U32).leBytes (uval x)).reverse) ∧
    (∀ x, (core.num.U64.to_le_bytes x).val.map uval = (uty .U64).leBytes (uval x) ∧
      (core.num.U64.to_be_bytes x).val.map uval = ((uty .U64).leBytes (uval x)).reverse) ∧
    (∀ x, (core.num.U128.to_le_bytes x).val.map uval = (uty .U128).leBytes (uval x) ∧
      (core.num.U128.to_be_bytes x).val.map uval = ((uty .U128).leBytes (uval x)).reverse) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have := toLE 1 x.bv
    simp only [core.num.U8.to_le_bytes, core.num.U8.to_be_bytes, Array.from_val, List.map_map, BitVec.toBEBytes, List.map_reverse]
    exact ⟨this, congrArg _ this⟩
  · have := toLE 2 x.bv
    simp only [core.num.U16.to_le_bytes, core.num.U16.to_be_bytes, Array.from_val, List.map_map, BitVec.toBEBytes, List.map_reverse]
    exact ⟨this, congrArg _ this⟩
  · have := toLE 4 x.bv
    simp only [core.num.U32.to_le_bytes, core.num.U32.to_be_bytes, Array.from_val, List.map_map, BitVec.toBEBytes, List.map_reverse]
    exact ⟨this, congrArg _ this⟩
  · have := toLE 8 x.bv
    simp only [core.num.U64.to_le_bytes, core.num.U64.to_be_bytes, Array.from_val, List.map_map, BitVec.toBEBytes, List.map_reverse]
    exact ⟨this, congrArg _ this⟩
  · have := toLE 16 x.bv
    simp only [core.num.U128.to_le_bytes, core.num.U128.to_be_bytes, Array.from_val, List.map_map, BitVec.toBEBytes, List.map_reverse]
    exact ⟨this, congrArg _ this⟩
theorem from_bytes :
    (∀ a, uval (core.num.U8.from_le_bytes a) = (uty .U8).ofLeBytes (a.val.map uval) ∧
      uval (core.num.U8.from_be_bytes a) = (uty .U8).ofLeBytes (a.val.map uval).reverse) ∧
    (∀ a, uval (core.num.U16.from_le_bytes a) = (uty .U16).ofLeBytes (a.val.map uval) ∧
      uval (core.num.U16.from_be_bytes a) = (uty .U16).ofLeBytes (a.val.map uval).reverse) ∧
    (∀ a, uval (core.num.U32.from_le_bytes a) = (uty .U32).ofLeBytes (a.val.map uval) ∧
      uval (core.num.U32.from_be_bytes a) = (uty .U32).ofLeBytes (a.val.map uval).reverse) ∧
    (∀ a, uval (core.num.U64.from_le_bytes a) = (uty .U64).ofLeBytes (a.val.map uval) ∧
      uval (core.num.U64.from_be_bytes a) = (uty .U64).ofLeBytes (a.val.map uval).reverse) ∧
    (∀ a, uval (core.num.U128.from_le_bytes a) = (uty .U128).ofLeBytes (a.val.map uval) ∧
      uval (core.num.U128.from_be_bytes a) = (uty .U128).ofLeBytes (a.val.map uval).reverse) := by
  have w {t : UScalarTy} (x : UScalar t) (z : Int) (h : uval x = z) : uval x = (uty t).wrap z := by
    have := (ufits _).1 (uval_fits x); rw [uwrap, ← h, Int.emod_eq_of_lt this.1 this.2]
  and_intros <;> intro a <;> constructor <;> apply w
  all_goals first
    | exact (fromLE _).trans (by rw [List.map_map]; rfl)
    | exact (fromLE (a.val.map U8.bv).reverse).trans (by simp only [List.map_reverse, List.map_map]; rfl)

end Lib
