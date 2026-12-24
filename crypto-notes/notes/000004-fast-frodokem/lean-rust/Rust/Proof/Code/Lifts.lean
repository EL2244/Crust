import Rust.Proof.Steps

/-! Widening conversions, and loads and stores of bytes in terms of sequences. -/

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

@[step] theorem from_U64_U8_spec (x : U8) :
    lift (core.convert.num.FromU64U8.from x) ⦃ y => y.val = x.val ∧ y.bv = x.bv.setWidth 64 ⦄ := by
  simp only [lift, WP.spec_ok]
  exact ⟨by simp, rfl⟩

@[step] theorem from_U32_U8_spec (x : U8) :
    lift (core.convert.num.FromU32U8.from x) ⦃ y => y.val = x.val ∧ y.bv = x.bv.setWidth 32 ⦄ := by
  simp only [lift, WP.spec_ok]
  exact ⟨by simp, rfl⟩

@[step] theorem from_Usize_U8_spec (x : U8) :
    lift (core.convert.num.FromUsizeU8.from x) ⦃ y => y.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok]
  simp

@[step] theorem from_U64_Bool_spec (b : Bool) :
    lift (core.convert.num.FromU64Bool.from b) ⦃ y => y.bv = if b then 1#64 else 0#64 ⦄ := by
  cases b <;> simp [lift, core.convert.num.FromU64Bool.from]

theorem and_U8 (x y : U8) : lift (x &&& y) ⦃ z => z.val = (x &&& y).val ∧ U8.bv z = x.bv &&& y.bv ⦄ :=
  UScalar.and_spec x y
theorem or_U8 (x y : U8) : lift (x ||| y) ⦃ z => z.val = (x ||| y).val ∧ U8.bv z = x.bv ||| y.bv ⦄ :=
  UScalar.or_spec x y
theorem xor_U8 (x y : U8) : lift (x ^^^ y) ⦃ z => z.val = (x ^^^ y).val ∧ U8.bv z = x.bv ^^^ y.bv ⦄ :=
  UScalar.xor_spec x y
theorem and_U32 (x y : U32) : lift (x &&& y) ⦃ z => z.val = (x &&& y).val ∧ U32.bv z = x.bv &&& y.bv ⦄ :=
  UScalar.and_spec x y
theorem or_U32 (x y : U32) : lift (x ||| y) ⦃ z => z.val = (x ||| y).val ∧ U32.bv z = x.bv ||| y.bv ⦄ :=
  UScalar.or_spec x y
theorem xor_U32 (x y : U32) : lift (x ^^^ y) ⦃ z => z.val = (x ^^^ y).val ∧ U32.bv z = x.bv ^^^ y.bv ⦄ :=
  UScalar.xor_spec x y
theorem and_U64 (x y : U64) : lift (x &&& y) ⦃ z => z.val = (x &&& y).val ∧ U64.bv z = x.bv &&& y.bv ⦄ :=
  UScalar.and_spec x y
theorem or_U64 (x y : U64) : lift (x ||| y) ⦃ z => z.val = (x ||| y).val ∧ U64.bv z = x.bv ||| y.bv ⦄ :=
  UScalar.or_spec x y
theorem xor_U64 (x y : U64) : lift (x ^^^ y) ⦃ z => z.val = (x ^^^ y).val ∧ U64.bv z = x.bv ^^^ y.bv ⦄ :=
  UScalar.xor_spec x y

theorem shr_U8 {ty} (x : U8) (y : UScalar ty) (h : y.val < 8) :
    x >>> y ⦃ z => z.val = x.val >>> y.val ∧ U8.bv z = x.bv >>> y.val ⦄ := UScalar.ShiftRight_spec x y h
theorem shl_U8 {ty} (x : U8) (y : UScalar ty) (h : y.val < 8) :
    x <<< y ⦃ z => z.val = x.val <<< y.val % U8.size ∧ U8.bv z = x.bv <<< y.val ⦄ :=
  UScalar.ShiftLeft_spec x y _ h (by simp [U8.size, U8.numBits, UScalar.size])
theorem shr_U32 {ty} (x : U32) (y : UScalar ty) (h : y.val < 32) :
    x >>> y ⦃ z => z.val = x.val >>> y.val ∧ U32.bv z = x.bv >>> y.val ⦄ := UScalar.ShiftRight_spec x y h
theorem shl_U32 {ty} (x : U32) (y : UScalar ty) (h : y.val < 32) :
    x <<< y ⦃ z => z.val = x.val <<< y.val % U32.size ∧ U32.bv z = x.bv <<< y.val ⦄ :=
  UScalar.ShiftLeft_spec x y _ h (by simp [U32.size, U32.numBits, UScalar.size])
theorem shr_U64 {ty} (x : U64) (y : UScalar ty) (h : y.val < 64) :
    x >>> y ⦃ z => z.val = x.val >>> y.val ∧ U64.bv z = x.bv >>> y.val ⦄ := UScalar.ShiftRight_spec x y h
theorem shl_U64 {ty} (x : U64) (y : UScalar ty) (h : y.val < 64) :
    x <<< y ⦃ z => z.val = x.val <<< y.val % U64.size ∧ U64.bv z = x.bv <<< y.val ⦄ :=
  UScalar.ShiftLeft_spec x y _ h (by simp [U64.size, U64.numBits, UScalar.size])

variable [Unspecified]

theorem slice_index8 (s : Aeneas.Std.Slice U8) (i : Usize) (h : i.val < s.length) :
    s.index_usize i ⦃ x => x.bv = Seq.index (by8 s.val) i.val ⦄ := by
  step*; rw [index_by8 _ _ h]; simp [*]
theorem slice_update8 (s : Aeneas.Std.Slice U8) (i : Usize) (x : U8) (h : i.val < s.length) :
    s.update i x ⦃ t => by8 t.val = Seq.update (by8 s.val) i.val x.bv ∧ t.length = s.length ⦄ := by
  step*; simp [*, by8_set]
theorem array_index8 {n : Usize} (s : Aeneas.Std.Array U8 n) (i : Usize) (h : i.val < n.val) :
    s.index_usize i ⦃ x => x.bv = Seq.index (by8 s.val) i.val ⦄ := by
  step*; rw [index_by8 _ _ (by simpa using h)]; simp [*]
theorem array_update8 {n : Usize} (s : Aeneas.Std.Array U8 n) (i : Usize) (x : U8) (h : i.val < n.val) :
    s.update i x ⦃ t => by8 t.val = Seq.update (by8 s.val) i.val x.bv ⦄ := by
  step*; simp [*, by8_set]
theorem len_array8 {n : Usize} (s : Aeneas.Std.Array U8 n) : Seq.len (by8 s.val) = n.val := by simp

end FrodoAsm.Verus.Kem
