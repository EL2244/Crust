import Sylvanite.TCB.Lib.View
/-! Clone, Copy, comparisons, Default, formatting, mem, conversions, Option and Result. -/
open Aeneas Aeneas.Std Result

namespace Lib
variable {α β ε φ : Type}

/-! ## Clone and Copy -/

theorem builtin_plain : Plain (BuiltinClone α) ∧ Plain (BuiltinCopy α).cloneInst :=
  ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, ⟨fun _ => rfl, fun _ _ => rfl⟩⟩

theorem clone_plain :
    Plain core.clone.CloneU8 ∧ Plain core.marker.CopyU8.cloneInst ∧
    Plain core.clone.CloneU16 ∧ Plain core.marker.CopyU16.cloneInst ∧
    Plain core.clone.CloneU32 ∧ Plain core.marker.CopyU32.cloneInst ∧
    Plain core.clone.CloneU64 ∧ Plain core.marker.CopyU64.cloneInst ∧
    Plain core.clone.CloneU128 ∧ Plain core.marker.CopyU128.cloneInst ∧
    Plain core.clone.CloneUsize ∧ Plain core.marker.CopyUsize.cloneInst ∧
    Plain core.clone.CloneI8 ∧ Plain core.marker.CopyI8.cloneInst ∧
    Plain core.clone.CloneI16 ∧ Plain core.marker.CopyI16.cloneInst ∧
    Plain core.clone.CloneI32 ∧ Plain core.marker.CopyI32.cloneInst ∧
    Plain core.clone.CloneI64 ∧ Plain core.marker.CopyI64.cloneInst ∧
    Plain core.clone.CloneI128 ∧ Plain core.marker.CopyI128.cloneInst ∧
    Plain core.clone.CloneIsize ∧ Plain core.marker.CopyIsize.cloneInst ∧
    Plain core.clone.CloneBool ∧ Plain core.core.marker.CopyBool.cloneInst := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem clone_fns :
    (∀ x, core.clone.impls.CloneU8.clone x = x) ∧
    (∀ x, core.clone.impls.CloneU16.clone x = x) ∧
    (∀ x, core.clone.impls.CloneU32.clone x = x) ∧
    (∀ x, core.clone.impls.CloneU64.clone x = x) ∧
    (∀ x, core.clone.impls.CloneU128.clone x = x) ∧
    (∀ x, core.clone.impls.CloneUsize.clone x = x) ∧
    (∀ x, core.clone.impls.CloneI8.clone x = x) ∧
    (∀ x, core.clone.impls.CloneI16.clone x = x) ∧
    (∀ x, core.clone.impls.CloneI32.clone x = x) ∧
    (∀ x, core.clone.impls.CloneI64.clone x = x) ∧
    (∀ x, core.clone.impls.CloneI128.clone x = x) ∧
    (∀ x, core.clone.impls.CloneIsize.clone x = x) ∧
    (∀ x, core.clone.impls.CloneBool.clone x = x) ∧ ∀ x : α, core.clone.impls.CloneShared.clone x = ok x := by
  simp [core.clone.impls.CloneShared.clone]

theorem clone_from_fns :
    (∀ x y, core.clone.impls.CloneU8.clone_from x y = y) ∧
    (∀ x y, core.clone.impls.CloneU16.clone_from x y = y) ∧
    (∀ x y, core.clone.impls.CloneU32.clone_from x y = y) ∧
    (∀ x y, core.clone.impls.CloneU64.clone_from x y = y) ∧
    (∀ x y, core.clone.impls.CloneU128.clone_from x y = y) ∧
    (∀ x y, core.clone.impls.CloneUsize.clone_from x y = y) ∧
    (∀ x y, core.clone.impls.CloneI8.clone_from x y = y) ∧
    (∀ x y, core.clone.impls.CloneI16.clone_from x y = y) ∧
    (∀ x y, core.clone.impls.CloneI32.clone_from x y = y) ∧
    (∀ x y, core.clone.impls.CloneI64.clone_from x y = y) ∧
    (∀ x y, core.clone.impls.CloneI128.clone_from x y = y) ∧
    (∀ x y, core.clone.impls.CloneIsize.clone_from x y = y) := by
  simp

/-- The provided clone_from clones its source. -/
theorem clone_from_default (c : core.clone.Clone α) (x y : α) : core.clone.Clone.clone_from.default c x y = c.clone y := rfl

/-! ## Comparisons -/

/-- The comparison traits of a type whose values are read as integers. -/
structure Compares (read : α → Int) (o : core.cmp.Ord α) : Prop where
  eq : ∀ x y, o.eqInst.partialEqInst.eq x y = ok (decide (read x = read y))
  ne : ∀ x y, o.eqInst.partialEqInst.ne x y = ok (decide (read x ≠ read y))
  same : o.partialOrdInst.partialEqInst = o.eqInst.partialEqInst
  lt : ∀ x y, o.partialOrdInst.lt x y = ok (decide (read x < read y))
  le : ∀ x y, o.partialOrdInst.le x y = ok (decide (read x ≤ read y))
  gt : ∀ x y, o.partialOrdInst.gt x y = ok (decide (read x > read y))
  ge : ∀ x y, o.partialOrdInst.ge x y = ok (decide (read x ≥ read y))
  partial_cmp : ∀ x y, o.partialOrdInst.partial_cmp x y = ok (some (compare (read x) (read y)))
  cmp : ∀ x y, o.cmp x y = ok (compare (read x) (read y))
  min : ∀ x y, Does (o.min x y) read (some (min (read x) (read y)))
  max : ∀ x y, Does (o.max x y) read (some (max (read x) (read y)))
  /-- Panics if lo > hi. -/
  clamp : ∀ x lo hi, Does (o.clamp x lo hi) read
    (if read lo ≤ read hi then some (Max.max (read lo) (Min.min (read x) (read hi))) else none)

private theorem cmp_cast (a b : Nat) : compare a b = compare (a : Int) (b : Int) := by
  simp only [compare, compareOfLessAndEq, Nat.cast_lt, Nat.cast_inj]

private theorem uclamp {t} (x lo hi : UScalar t) : Does (UScalar.clamp x lo hi) uval
    (if uval lo ≤ uval hi then some (Max.max (uval lo) (Min.min (uval x) (uval hi))) else none) := by
  unfold UScalar.clamp massert uval
  by_cases h : lo.val ≤ hi.val
  · simp only [h, Nat.cast_le, if_true, bind_tc_ok]
    split_ifs <;> simp only [Does, ok.injEq, exists_eq_left'] <;> omega
  · simp [h, Does]

private theorem iclamp {t} (x lo hi : IScalar t) : Does (IScalar.clamp x lo hi) IScalar.val
    (if lo.val ≤ hi.val then some (Max.max lo.val (Min.min x.val hi.val)) else none) := by
  unfold IScalar.clamp massert
  by_cases h : lo.val ≤ hi.val
  · simp only [h, if_true, bind_tc_ok]
    split_ifs <;> simp only [Does, ok.injEq, exists_eq_left'] <;> omega
  · simp [h, Does]

theorem ord_U8 : Compares uval core.cmp.OrdU8 where
  eq x y := by simp [uval, UScalar.eq_equiv]
  ne x y := by simp [uval, UScalar.eq_equiv]
  same := rfl
  lt x y := by simp [uval, core.cmp.impls.PartialOrdU8.lt]
  le x y := by simp [uval, core.cmp.impls.PartialOrdU8.le]
  gt x y := by simp [uval, core.cmp.impls.PartialOrdU8.gt]
  ge x y := by simp [uval, core.cmp.impls.PartialOrdU8.ge]
  partial_cmp x y := by simp [uval, core.cmp.impls.PartialOrdU8.partial_cmp, cmp_cast]
  cmp x y := by simp [uval, cmp_cast]
  min x y := by simp [Does, uval]
  max x y := by simp [Does, uval]
  clamp := uclamp

theorem ord_U16 : Compares uval core.cmp.OrdU16 where
  eq x y := by simp [uval, UScalar.eq_equiv]
  ne x y := by simp [uval, UScalar.eq_equiv]
  same := rfl
  lt x y := by simp [uval, core.cmp.impls.PartialOrdU16.lt]
  le x y := by simp [uval, core.cmp.impls.PartialOrdU16.le]
  gt x y := by simp [uval, core.cmp.impls.PartialOrdU16.gt]
  ge x y := by simp [uval, core.cmp.impls.PartialOrdU16.ge]
  partial_cmp x y := by simp [uval, core.cmp.impls.PartialOrdU16.partial_cmp, cmp_cast]
  cmp x y := by simp [uval, cmp_cast]
  min x y := by simp [Does, uval]
  max x y := by simp [Does, uval]
  clamp := uclamp

theorem ord_U32 : Compares uval core.cmp.OrdU32 where
  eq x y := by simp [uval, UScalar.eq_equiv]
  ne x y := by simp [uval, UScalar.eq_equiv]
  same := rfl
  lt x y := by simp [uval, core.cmp.impls.PartialOrdU32.lt]
  le x y := by simp [uval, core.cmp.impls.PartialOrdU32.le]
  gt x y := by simp [uval, core.cmp.impls.PartialOrdU32.gt]
  ge x y := by simp [uval, core.cmp.impls.PartialOrdU32.ge]
  partial_cmp x y := by simp [uval, core.cmp.impls.PartialOrdU32.partial_cmp, cmp_cast]
  cmp x y := by simp [uval, cmp_cast]
  min x y := by simp [Does, uval]
  max x y := by simp [Does, uval]
  clamp := uclamp

theorem ord_U64 : Compares uval core.cmp.OrdU64 where
  eq x y := by simp [uval, UScalar.eq_equiv]
  ne x y := by simp [uval, UScalar.eq_equiv]
  same := rfl
  lt x y := by simp [uval, core.cmp.impls.PartialOrdU64.lt]
  le x y := by simp [uval, core.cmp.impls.PartialOrdU64.le]
  gt x y := by simp [uval, core.cmp.impls.PartialOrdU64.gt]
  ge x y := by simp [uval, core.cmp.impls.PartialOrdU64.ge]
  partial_cmp x y := by simp [uval, core.cmp.impls.PartialOrdU64.partial_cmp, cmp_cast]
  cmp x y := by simp [uval, cmp_cast]
  min x y := by simp [Does, uval]
  max x y := by simp [Does, uval]
  clamp := uclamp

theorem ord_U128 : Compares uval core.cmp.OrdU128 where
  eq x y := by simp [uval, UScalar.eq_equiv]
  ne x y := by simp [uval, UScalar.eq_equiv]
  same := rfl
  lt x y := by simp [uval, core.cmp.impls.PartialOrdU128.lt]
  le x y := by simp [uval, core.cmp.impls.PartialOrdU128.le]
  gt x y := by simp [uval, core.cmp.impls.PartialOrdU128.gt]
  ge x y := by simp [uval, core.cmp.impls.PartialOrdU128.ge]
  partial_cmp x y := by simp [uval, core.cmp.impls.PartialOrdU128.partial_cmp, cmp_cast]
  cmp x y := by simp [uval, cmp_cast]
  min x y := by simp [Does, uval]
  max x y := by simp [Does, uval]
  clamp := uclamp

theorem ord_Usize : Compares uval core.cmp.OrdUsize where
  eq x y := by simp [uval, UScalar.eq_equiv]
  ne x y := by simp [uval, UScalar.eq_equiv]
  same := rfl
  lt x y := by simp [uval, core.cmp.impls.PartialOrdUsize.lt]
  le x y := by simp [uval, core.cmp.impls.PartialOrdUsize.le]
  gt x y := by simp [uval, core.cmp.impls.PartialOrdUsize.gt]
  ge x y := by simp [uval, core.cmp.impls.PartialOrdUsize.ge]
  partial_cmp x y := by simp [uval, core.cmp.impls.PartialOrdUsize.partial_cmp, cmp_cast]
  cmp x y := by simp [uval, cmp_cast]
  min x y := by simp [Does, uval]
  max x y := by simp [Does, uval]
  clamp := uclamp

theorem ord_I8 : Compares IScalar.val core.cmp.OrdI8 where
  eq x y := by simp [IScalar.eq_equiv]
  ne x y := by simp [IScalar.eq_equiv]
  same := rfl
  lt x y := by simp [core.cmp.impls.PartialOrdI8.lt]
  le x y := by simp [core.cmp.impls.PartialOrdI8.le]
  gt x y := by simp [core.cmp.impls.PartialOrdI8.gt]
  ge x y := by simp [core.cmp.impls.PartialOrdI8.ge]
  partial_cmp x y := by simp [core.cmp.impls.PartialOrdI8.partial_cmp]
  cmp x y := by simp
  min x y := by simp [Does]
  max x y := by simp [Does]
  clamp := iclamp

theorem ord_I16 : Compares IScalar.val core.cmp.OrdI16 where
  eq x y := by simp [IScalar.eq_equiv]
  ne x y := by simp [IScalar.eq_equiv]
  same := rfl
  lt x y := by simp [core.cmp.impls.PartialOrdI16.lt]
  le x y := by simp [core.cmp.impls.PartialOrdI16.le]
  gt x y := by simp [core.cmp.impls.PartialOrdI16.gt]
  ge x y := by simp [core.cmp.impls.PartialOrdI16.ge]
  partial_cmp x y := by simp [core.cmp.impls.PartialOrdI16.partial_cmp]
  cmp x y := by simp
  min x y := by simp [Does]
  max x y := by simp [Does]
  clamp := iclamp

theorem ord_I32 : Compares IScalar.val core.cmp.OrdI32 where
  eq x y := by simp [IScalar.eq_equiv]
  ne x y := by simp [IScalar.eq_equiv]
  same := rfl
  lt x y := by simp [core.cmp.impls.PartialOrdI32.lt]
  le x y := by simp [core.cmp.impls.PartialOrdI32.le]
  gt x y := by simp [core.cmp.impls.PartialOrdI32.gt]
  ge x y := by simp [core.cmp.impls.PartialOrdI32.ge]
  partial_cmp x y := by simp [core.cmp.impls.PartialOrdI32.partial_cmp]
  cmp x y := by simp
  min x y := by simp [Does]
  max x y := by simp [Does]
  clamp := iclamp

theorem ord_I64 : Compares IScalar.val core.cmp.OrdI64 where
  eq x y := by simp [IScalar.eq_equiv]
  ne x y := by simp [IScalar.eq_equiv]
  same := rfl
  lt x y := by simp [core.cmp.impls.PartialOrdI64.lt]
  le x y := by simp [core.cmp.impls.PartialOrdI64.le]
  gt x y := by simp [core.cmp.impls.PartialOrdI64.gt]
  ge x y := by simp [core.cmp.impls.PartialOrdI64.ge]
  partial_cmp x y := by simp [core.cmp.impls.PartialOrdI64.partial_cmp]
  cmp x y := by simp
  min x y := by simp [Does]
  max x y := by simp [Does]
  clamp := iclamp

theorem ord_I128 : Compares IScalar.val core.cmp.OrdI128 where
  eq x y := by simp [IScalar.eq_equiv]
  ne x y := by simp [IScalar.eq_equiv]
  same := rfl
  lt x y := by simp [core.cmp.impls.PartialOrdI128.lt]
  le x y := by simp [core.cmp.impls.PartialOrdI128.le]
  gt x y := by simp [core.cmp.impls.PartialOrdI128.gt]
  ge x y := by simp [core.cmp.impls.PartialOrdI128.ge]
  partial_cmp x y := by simp [core.cmp.impls.PartialOrdI128.partial_cmp]
  cmp x y := by simp
  min x y := by simp [Does]
  max x y := by simp [Does]
  clamp := iclamp

theorem ord_Isize : Compares IScalar.val core.cmp.OrdIsize where
  eq x y := by simp [IScalar.eq_equiv]
  ne x y := by simp [IScalar.eq_equiv]
  same := rfl
  lt x y := by simp [core.cmp.impls.PartialOrdIsize.lt]
  le x y := by simp [core.cmp.impls.PartialOrdIsize.le]
  gt x y := by simp [core.cmp.impls.PartialOrdIsize.gt]
  ge x y := by simp [core.cmp.impls.PartialOrdIsize.ge]
  partial_cmp x y := by simp [core.cmp.impls.PartialOrdIsize.partial_cmp]
  cmp x y := by simp
  min x y := by simp [Does]
  max x y := by simp [Does]
  clamp := iclamp

/-- The named implementations and methods are the parts of Ord. -/
theorem ord_parts :
    (core.cmp.OrdU8.eqInst = core.cmp.EqU8 ∧ core.cmp.OrdU8.partialOrdInst = core.cmp.PartialOrdU8 ∧
      core.cmp.EqU8.partialEqInst = core.cmp.PartialEqU8 ∧ ∀ x y z,
      core.cmp.PartialEqU8.eq x y = ok (core.cmp.impls.PartialEqU8.eq x y) ∧
      core.cmp.PartialEqU8.ne x y = ok (core.cmp.impls.PartialEqU8.ne x y) ∧
      core.cmp.PartialOrdU8.lt x y = ok (core.cmp.impls.PartialOrdU8.lt x y) ∧
      core.cmp.PartialOrdU8.le x y = ok (core.cmp.impls.PartialOrdU8.le x y) ∧
      core.cmp.PartialOrdU8.gt x y = ok (core.cmp.impls.PartialOrdU8.gt x y) ∧
      core.cmp.PartialOrdU8.ge x y = ok (core.cmp.impls.PartialOrdU8.ge x y) ∧
      core.cmp.PartialOrdU8.partial_cmp x y = ok (core.cmp.impls.PartialOrdU8.partial_cmp x y) ∧
      core.cmp.OrdU8.cmp x y = ok (core.cmp.impls.OrdU8.cmp x y) ∧
      core.cmp.OrdU8.min x y = ok (core.cmp.impls.OrdU8.min x y) ∧
      core.cmp.OrdU8.max x y = ok (core.cmp.impls.OrdU8.max x y) ∧
      core.cmp.OrdU8.clamp x y z = core.cmp.impls.OrdU8.clamp x y z) ∧
    (core.cmp.OrdU16.eqInst = core.cmp.EqU16 ∧ core.cmp.OrdU16.partialOrdInst = core.cmp.PartialOrdU16 ∧
      core.cmp.EqU16.partialEqInst = core.cmp.PartialEqU16 ∧ ∀ x y z,
      core.cmp.PartialEqU16.eq x y = ok (core.cmp.impls.PartialEqU16.eq x y) ∧
      core.cmp.PartialEqU16.ne x y = ok (core.cmp.impls.PartialEqU16.ne x y) ∧
      core.cmp.PartialOrdU16.lt x y = ok (core.cmp.impls.PartialOrdU16.lt x y) ∧
      core.cmp.PartialOrdU16.le x y = ok (core.cmp.impls.PartialOrdU16.le x y) ∧
      core.cmp.PartialOrdU16.gt x y = ok (core.cmp.impls.PartialOrdU16.gt x y) ∧
      core.cmp.PartialOrdU16.ge x y = ok (core.cmp.impls.PartialOrdU16.ge x y) ∧
      core.cmp.PartialOrdU16.partial_cmp x y = ok (core.cmp.impls.PartialOrdU16.partial_cmp x y) ∧
      core.cmp.OrdU16.cmp x y = ok (core.cmp.impls.OrdU16.cmp x y) ∧
      core.cmp.OrdU16.min x y = ok (core.cmp.impls.OrdU16.min x y) ∧
      core.cmp.OrdU16.max x y = ok (core.cmp.impls.OrdU16.max x y) ∧
      core.cmp.OrdU16.clamp x y z = core.cmp.impls.OrdU16.clamp x y z) ∧
    (core.cmp.OrdU32.eqInst = core.cmp.EqU32 ∧ core.cmp.OrdU32.partialOrdInst = core.cmp.PartialOrdU32 ∧
      core.cmp.EqU32.partialEqInst = core.cmp.PartialEqU32 ∧ ∀ x y z,
      core.cmp.PartialEqU32.eq x y = ok (core.cmp.impls.PartialEqU32.eq x y) ∧
      core.cmp.PartialEqU32.ne x y = ok (core.cmp.impls.PartialEqU32.ne x y) ∧
      core.cmp.PartialOrdU32.lt x y = ok (core.cmp.impls.PartialOrdU32.lt x y) ∧
      core.cmp.PartialOrdU32.le x y = ok (core.cmp.impls.PartialOrdU32.le x y) ∧
      core.cmp.PartialOrdU32.gt x y = ok (core.cmp.impls.PartialOrdU32.gt x y) ∧
      core.cmp.PartialOrdU32.ge x y = ok (core.cmp.impls.PartialOrdU32.ge x y) ∧
      core.cmp.PartialOrdU32.partial_cmp x y = ok (core.cmp.impls.PartialOrdU32.partial_cmp x y) ∧
      core.cmp.OrdU32.cmp x y = ok (core.cmp.impls.OrdU32.cmp x y) ∧
      core.cmp.OrdU32.min x y = ok (core.cmp.impls.OrdU32.min x y) ∧
      core.cmp.OrdU32.max x y = ok (core.cmp.impls.OrdU32.max x y) ∧
      core.cmp.OrdU32.clamp x y z = core.cmp.impls.OrdU32.clamp x y z) ∧
    (core.cmp.OrdU64.eqInst = core.cmp.EqU64 ∧ core.cmp.OrdU64.partialOrdInst = core.cmp.PartialOrdU64 ∧
      core.cmp.EqU64.partialEqInst = core.cmp.PartialEqU64 ∧ ∀ x y z,
      core.cmp.PartialEqU64.eq x y = ok (core.cmp.impls.PartialEqU64.eq x y) ∧
      core.cmp.PartialEqU64.ne x y = ok (core.cmp.impls.PartialEqU64.ne x y) ∧
      core.cmp.PartialOrdU64.lt x y = ok (core.cmp.impls.PartialOrdU64.lt x y) ∧
      core.cmp.PartialOrdU64.le x y = ok (core.cmp.impls.PartialOrdU64.le x y) ∧
      core.cmp.PartialOrdU64.gt x y = ok (core.cmp.impls.PartialOrdU64.gt x y) ∧
      core.cmp.PartialOrdU64.ge x y = ok (core.cmp.impls.PartialOrdU64.ge x y) ∧
      core.cmp.PartialOrdU64.partial_cmp x y = ok (core.cmp.impls.PartialOrdU64.partial_cmp x y) ∧
      core.cmp.OrdU64.cmp x y = ok (core.cmp.impls.OrdU64.cmp x y) ∧
      core.cmp.OrdU64.min x y = ok (core.cmp.impls.OrdU64.min x y) ∧
      core.cmp.OrdU64.max x y = ok (core.cmp.impls.OrdU64.max x y) ∧
      core.cmp.OrdU64.clamp x y z = core.cmp.impls.OrdU64.clamp x y z) ∧
    (core.cmp.OrdU128.eqInst = core.cmp.EqU128 ∧ core.cmp.OrdU128.partialOrdInst = core.cmp.PartialOrdU128 ∧
      core.cmp.EqU128.partialEqInst = core.cmp.PartialEqU128 ∧ ∀ x y z,
      core.cmp.PartialEqU128.eq x y = ok (core.cmp.impls.PartialEqU128.eq x y) ∧
      core.cmp.PartialEqU128.ne x y = ok (core.cmp.impls.PartialEqU128.ne x y) ∧
      core.cmp.PartialOrdU128.lt x y = ok (core.cmp.impls.PartialOrdU128.lt x y) ∧
      core.cmp.PartialOrdU128.le x y = ok (core.cmp.impls.PartialOrdU128.le x y) ∧
      core.cmp.PartialOrdU128.gt x y = ok (core.cmp.impls.PartialOrdU128.gt x y) ∧
      core.cmp.PartialOrdU128.ge x y = ok (core.cmp.impls.PartialOrdU128.ge x y) ∧
      core.cmp.PartialOrdU128.partial_cmp x y = ok (core.cmp.impls.PartialOrdU128.partial_cmp x y) ∧
      core.cmp.OrdU128.cmp x y = ok (core.cmp.impls.OrdU128.cmp x y) ∧
      core.cmp.OrdU128.min x y = ok (core.cmp.impls.OrdU128.min x y) ∧
      core.cmp.OrdU128.max x y = ok (core.cmp.impls.OrdU128.max x y) ∧
      core.cmp.OrdU128.clamp x y z = core.cmp.impls.OrdU128.clamp x y z) ∧
    (core.cmp.OrdUsize.eqInst = core.cmp.EqUsize ∧ core.cmp.OrdUsize.partialOrdInst = core.cmp.PartialOrdUsize ∧
      core.cmp.EqUsize.partialEqInst = core.cmp.PartialEqUsize ∧ ∀ x y z,
      core.cmp.PartialEqUsize.eq x y = ok (core.cmp.impls.PartialEqUsize.eq x y) ∧
      core.cmp.PartialEqUsize.ne x y = ok (core.cmp.impls.PartialEqUsize.ne x y) ∧
      core.cmp.PartialOrdUsize.lt x y = ok (core.cmp.impls.PartialOrdUsize.lt x y) ∧
      core.cmp.PartialOrdUsize.le x y = ok (core.cmp.impls.PartialOrdUsize.le x y) ∧
      core.cmp.PartialOrdUsize.gt x y = ok (core.cmp.impls.PartialOrdUsize.gt x y) ∧
      core.cmp.PartialOrdUsize.ge x y = ok (core.cmp.impls.PartialOrdUsize.ge x y) ∧
      core.cmp.PartialOrdUsize.partial_cmp x y = ok (core.cmp.impls.PartialOrdUsize.partial_cmp x y) ∧
      core.cmp.OrdUsize.cmp x y = ok (core.cmp.impls.OrdUsize.cmp x y) ∧
      core.cmp.OrdUsize.min x y = ok (core.cmp.impls.OrdUsize.min x y) ∧
      core.cmp.OrdUsize.max x y = ok (core.cmp.impls.OrdUsize.max x y) ∧
      core.cmp.OrdUsize.clamp x y z = core.cmp.impls.OrdUsize.clamp x y z) ∧
    (core.cmp.OrdI8.eqInst = core.cmp.EqI8 ∧ core.cmp.OrdI8.partialOrdInst = core.cmp.PartialOrdI8 ∧
      core.cmp.EqI8.partialEqInst = core.cmp.PartialEqI8 ∧ ∀ x y z,
      core.cmp.PartialEqI8.eq x y = ok (core.cmp.impls.PartialEqI8.eq x y) ∧
      core.cmp.PartialEqI8.ne x y = ok (core.cmp.impls.PartialEqI8.ne x y) ∧
      core.cmp.PartialOrdI8.lt x y = ok (core.cmp.impls.PartialOrdI8.lt x y) ∧
      core.cmp.PartialOrdI8.le x y = ok (core.cmp.impls.PartialOrdI8.le x y) ∧
      core.cmp.PartialOrdI8.gt x y = ok (core.cmp.impls.PartialOrdI8.gt x y) ∧
      core.cmp.PartialOrdI8.ge x y = ok (core.cmp.impls.PartialOrdI8.ge x y) ∧
      core.cmp.PartialOrdI8.partial_cmp x y = ok (core.cmp.impls.PartialOrdI8.partial_cmp x y) ∧
      core.cmp.OrdI8.cmp x y = ok (core.cmp.impls.OrdI8.cmp x y) ∧
      core.cmp.OrdI8.min x y = ok (core.cmp.impls.OrdI8.min x y) ∧
      core.cmp.OrdI8.max x y = ok (core.cmp.impls.OrdI8.max x y) ∧
      core.cmp.OrdI8.clamp x y z = core.cmp.impls.OrdI8.clamp x y z) ∧
    (core.cmp.OrdI16.eqInst = core.cmp.EqI16 ∧ core.cmp.OrdI16.partialOrdInst = core.cmp.PartialOrdI16 ∧
      core.cmp.EqI16.partialEqInst = core.cmp.PartialEqI16 ∧ ∀ x y z,
      core.cmp.PartialEqI16.eq x y = ok (core.cmp.impls.PartialEqI16.eq x y) ∧
      core.cmp.PartialEqI16.ne x y = ok (core.cmp.impls.PartialEqI16.ne x y) ∧
      core.cmp.PartialOrdI16.lt x y = ok (core.cmp.impls.PartialOrdI16.lt x y) ∧
      core.cmp.PartialOrdI16.le x y = ok (core.cmp.impls.PartialOrdI16.le x y) ∧
      core.cmp.PartialOrdI16.gt x y = ok (core.cmp.impls.PartialOrdI16.gt x y) ∧
      core.cmp.PartialOrdI16.ge x y = ok (core.cmp.impls.PartialOrdI16.ge x y) ∧
      core.cmp.PartialOrdI16.partial_cmp x y = ok (core.cmp.impls.PartialOrdI16.partial_cmp x y) ∧
      core.cmp.OrdI16.cmp x y = ok (core.cmp.impls.OrdI16.cmp x y) ∧
      core.cmp.OrdI16.min x y = ok (core.cmp.impls.OrdI16.min x y) ∧
      core.cmp.OrdI16.max x y = ok (core.cmp.impls.OrdI16.max x y) ∧
      core.cmp.OrdI16.clamp x y z = core.cmp.impls.OrdI16.clamp x y z) ∧
    (core.cmp.OrdI32.eqInst = core.cmp.EqI32 ∧ core.cmp.OrdI32.partialOrdInst = core.cmp.PartialOrdI32 ∧
      core.cmp.EqI32.partialEqInst = core.cmp.PartialEqI32 ∧ ∀ x y z,
      core.cmp.PartialEqI32.eq x y = ok (core.cmp.impls.PartialEqI32.eq x y) ∧
      core.cmp.PartialEqI32.ne x y = ok (core.cmp.impls.PartialEqI32.ne x y) ∧
      core.cmp.PartialOrdI32.lt x y = ok (core.cmp.impls.PartialOrdI32.lt x y) ∧
      core.cmp.PartialOrdI32.le x y = ok (core.cmp.impls.PartialOrdI32.le x y) ∧
      core.cmp.PartialOrdI32.gt x y = ok (core.cmp.impls.PartialOrdI32.gt x y) ∧
      core.cmp.PartialOrdI32.ge x y = ok (core.cmp.impls.PartialOrdI32.ge x y) ∧
      core.cmp.PartialOrdI32.partial_cmp x y = ok (core.cmp.impls.PartialOrdI32.partial_cmp x y) ∧
      core.cmp.OrdI32.cmp x y = ok (core.cmp.impls.OrdI32.cmp x y) ∧
      core.cmp.OrdI32.min x y = ok (core.cmp.impls.OrdI32.min x y) ∧
      core.cmp.OrdI32.max x y = ok (core.cmp.impls.OrdI32.max x y) ∧
      core.cmp.OrdI32.clamp x y z = core.cmp.impls.OrdI32.clamp x y z) ∧
    (core.cmp.OrdI64.eqInst = core.cmp.EqI64 ∧ core.cmp.OrdI64.partialOrdInst = core.cmp.PartialOrdI64 ∧
      core.cmp.EqI64.partialEqInst = core.cmp.PartialEqI64 ∧ ∀ x y z,
      core.cmp.PartialEqI64.eq x y = ok (core.cmp.impls.PartialEqI64.eq x y) ∧
      core.cmp.PartialEqI64.ne x y = ok (core.cmp.impls.PartialEqI64.ne x y) ∧
      core.cmp.PartialOrdI64.lt x y = ok (core.cmp.impls.PartialOrdI64.lt x y) ∧
      core.cmp.PartialOrdI64.le x y = ok (core.cmp.impls.PartialOrdI64.le x y) ∧
      core.cmp.PartialOrdI64.gt x y = ok (core.cmp.impls.PartialOrdI64.gt x y) ∧
      core.cmp.PartialOrdI64.ge x y = ok (core.cmp.impls.PartialOrdI64.ge x y) ∧
      core.cmp.PartialOrdI64.partial_cmp x y = ok (core.cmp.impls.PartialOrdI64.partial_cmp x y) ∧
      core.cmp.OrdI64.cmp x y = ok (core.cmp.impls.OrdI64.cmp x y) ∧
      core.cmp.OrdI64.min x y = ok (core.cmp.impls.OrdI64.min x y) ∧
      core.cmp.OrdI64.max x y = ok (core.cmp.impls.OrdI64.max x y) ∧
      core.cmp.OrdI64.clamp x y z = core.cmp.impls.OrdI64.clamp x y z) ∧
    (core.cmp.OrdI128.eqInst = core.cmp.EqI128 ∧ core.cmp.OrdI128.partialOrdInst = core.cmp.PartialOrdI128 ∧
      core.cmp.EqI128.partialEqInst = core.cmp.PartialEqI128 ∧ ∀ x y z,
      core.cmp.PartialEqI128.eq x y = ok (core.cmp.impls.PartialEqI128.eq x y) ∧
      core.cmp.PartialEqI128.ne x y = ok (core.cmp.impls.PartialEqI128.ne x y) ∧
      core.cmp.PartialOrdI128.lt x y = ok (core.cmp.impls.PartialOrdI128.lt x y) ∧
      core.cmp.PartialOrdI128.le x y = ok (core.cmp.impls.PartialOrdI128.le x y) ∧
      core.cmp.PartialOrdI128.gt x y = ok (core.cmp.impls.PartialOrdI128.gt x y) ∧
      core.cmp.PartialOrdI128.ge x y = ok (core.cmp.impls.PartialOrdI128.ge x y) ∧
      core.cmp.PartialOrdI128.partial_cmp x y = ok (core.cmp.impls.PartialOrdI128.partial_cmp x y) ∧
      core.cmp.OrdI128.cmp x y = ok (core.cmp.impls.OrdI128.cmp x y) ∧
      core.cmp.OrdI128.min x y = ok (core.cmp.impls.OrdI128.min x y) ∧
      core.cmp.OrdI128.max x y = ok (core.cmp.impls.OrdI128.max x y) ∧
      core.cmp.OrdI128.clamp x y z = core.cmp.impls.OrdI128.clamp x y z) ∧
    (core.cmp.OrdIsize.eqInst = core.cmp.EqIsize ∧ core.cmp.OrdIsize.partialOrdInst = core.cmp.PartialOrdIsize ∧
      core.cmp.EqIsize.partialEqInst = core.cmp.PartialEqIsize ∧ ∀ x y z,
      core.cmp.PartialEqIsize.eq x y = ok (core.cmp.impls.PartialEqIsize.eq x y) ∧
      core.cmp.PartialEqIsize.ne x y = ok (core.cmp.impls.PartialEqIsize.ne x y) ∧
      core.cmp.PartialOrdIsize.lt x y = ok (core.cmp.impls.PartialOrdIsize.lt x y) ∧
      core.cmp.PartialOrdIsize.le x y = ok (core.cmp.impls.PartialOrdIsize.le x y) ∧
      core.cmp.PartialOrdIsize.gt x y = ok (core.cmp.impls.PartialOrdIsize.gt x y) ∧
      core.cmp.PartialOrdIsize.ge x y = ok (core.cmp.impls.PartialOrdIsize.ge x y) ∧
      core.cmp.PartialOrdIsize.partial_cmp x y = ok (core.cmp.impls.PartialOrdIsize.partial_cmp x y) ∧
      core.cmp.OrdIsize.cmp x y = ok (core.cmp.impls.OrdIsize.cmp x y) ∧
      core.cmp.OrdIsize.min x y = ok (core.cmp.impls.OrdIsize.min x y) ∧
      core.cmp.OrdIsize.max x y = ok (core.cmp.impls.OrdIsize.max x y) ∧
      core.cmp.OrdIsize.clamp x y z = core.cmp.impls.OrdIsize.clamp x y z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨rfl, rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- cmp::min and cmp::max call the trait's methods. -/
theorem cmp_min_max (o : core.cmp.Ord α) (x y : α) : core.cmp.min o x y = o.min x y ∧ core.cmp.max o x y = o.max x y :=
  ⟨rfl, rfl⟩

/-- The provided min and max: `if other < self { other } else { self }` and `if other < self { self } else { other }`. -/
theorem min_max_default (o : core.cmp.Ord α) (x y : α) (b : Bool) (h : o.partialOrdInst.lt y x = ok b) :
    core.cmp.Ord.min.trait_default o x y = ok (if b then y else x) ∧
    core.cmp.Ord.max.default o.partialOrdInst.lt x y = ok (if b then x else y) := by
  cases b <;> simp [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default,
    core.cmp.Ord.max.default, core.cmp.Ord.min_body, core.cmp.Ord.max_body, h]

/-- The provided clamp asserts lo ≤ hi, then returns lo if x < lo, hi if x > hi, else x. -/
theorem clamp_default (o : core.cmp.Ord α) (x lo hi : α) (a b c : Bool) (ha : o.partialOrdInst.le lo hi = ok a)
    (hb : o.partialOrdInst.lt x lo = ok b) (hc : o.partialOrdInst.gt x hi = ok c) :
    Does (core.cmp.Ord.clamp.default o.partialOrdInst.le o.partialOrdInst.lt o.partialOrdInst.gt x lo hi) id (if a then some (if b then lo else if c then hi else x) else none) := by
  cases a <;> cases b <;> cases c <;> simp [core.cmp.Ord.clamp.default,
    core.cmp.Ord.clamp_body, massert, Does, *]

/-- The provided ne negates eq. -/
theorem ne_default (p : core.cmp.PartialEq α β) (x : α) (y : β) (b : Bool) (h : p.eq x y = ok b) :
    core.cmp.PartialEq.ne.trait_default p x y = ok (!b) ∧ core.cmp.PartialEq.ne.default p.eq x y = ok (!b) ∧
    ({ eq := p.eq } : core.cmp.PartialEq α β).ne x y = ok (!b) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, h]

/-- The provided lt, le, gt and ge read partial_cmp. -/
theorem partialOrd_default (p : core.cmp.PartialOrd α β) (x : α) (y : β) (c : Option Ordering) (h : p.partial_cmp x y = ok c) :
    core.cmp.PartialOrd.lt.default p.partial_cmp x y = ok (c == some .lt) ∧
    core.cmp.PartialOrd.le.default p.partial_cmp x y = ok (c == some .lt || c == some .eq) ∧
    core.cmp.PartialOrd.gt.default p.partial_cmp x y = ok (c == some .gt) ∧
    core.cmp.PartialOrd.ge.default p.partial_cmp x y = ok (c == some .gt || c == some .eq) := by
  rcases c with _ | _ | _ | _ <;> simp [core.cmp.PartialOrd.lt.default,
    core.cmp.PartialOrd.le.default, core.cmp.PartialOrd.gt.default, core.cmp.PartialOrd.ge.default,
    core.cmp.PartialOrd.lt_body, core.cmp.PartialOrd.le_body, core.cmp.PartialOrd.gt_body, core.cmp.PartialOrd.ge_body, h]

theorem eq_bool_unit (a b : Bool) :
    core.cmp.PartialEqBool.eq a b = ok (a == b) ∧ core.cmp.PartialEqBool.ne a b = ok (a != b) ∧
    core.cmp.impls.PartialEqBool.eq a b = ok (a == b) ∧
    core.cmp.PartialEqUnit.eq () () = ok true ∧ core.cmp.PartialEqUnit.ne () () = ok false := by
  cases a <;> cases b <;> simp [core.cmp.impls.PartialEqBool.eq]

theorem unit_fns :
    core.cmp.impls.PartialEqUnit.eq () () = ok true ∧ core.cmp.impls.PartialEqUnit.ne () () = ok false ∧
    core.cmp.impls.PartialOrdUnit.partial_cmp () () = ok (some .eq) ∧ core.cmp.impls.OrdUnit.cmp () () = ok .eq :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- References compare what they point to. -/
theorem eq_shared (p : core.cmp.PartialEq α β) (x : α) (y : β) :
    core.cmp.PartialEqShared p = p ∧ core.cmp.impls.PartialEqShared.eq p x y = p.eq x y ∧
    core.cmp.impls.PartialEqShared.ne p x y = p.ne x y := ⟨rfl, rfl, rfl⟩

/-! ## Default -/

theorem default_zero :
    ((core.default.DefaultU8).default = ok core.default.DefaultU8.default ∧ core.default.DefaultU8.default.val = 0) ∧
    ((core.default.DefaultU16).default = ok core.default.DefaultU16.default ∧ core.default.DefaultU16.default.val = 0) ∧
    ((core.default.DefaultU32).default = ok core.default.DefaultU32.default ∧ core.default.DefaultU32.default.val = 0) ∧
    ((core.default.DefaultU64).default = ok core.default.DefaultU64.default ∧ core.default.DefaultU64.default.val = 0) ∧
    ((core.default.DefaultU128).default = ok core.default.DefaultU128.default ∧ core.default.DefaultU128.default.val = 0) ∧
    ((core.default.DefaultUsize).default = ok core.default.DefaultUsize.default ∧ core.default.DefaultUsize.default.val = 0) ∧
    ((core.default.DefaultI8).default = ok core.default.DefaultI8.default ∧ core.default.DefaultI8.default.val = 0) ∧
    ((core.default.DefaultI16).default = ok core.default.DefaultI16.default ∧ core.default.DefaultI16.default.val = 0) ∧
    ((core.default.DefaultI32).default = ok core.default.DefaultI32.default ∧ core.default.DefaultI32.default.val = 0) ∧
    ((core.default.DefaultI64).default = ok core.default.DefaultI64.default ∧ core.default.DefaultI64.default.val = 0) ∧
    ((core.default.DefaultI128).default = ok core.default.DefaultI128.default ∧ core.default.DefaultI128.default.val = 0) ∧
    ((core.default.DefaultIsize).default = ok core.default.DefaultIsize.default ∧ core.default.DefaultIsize.default.val = 0) ∧
    core.default.DefaultBool.default = ok false := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, rfl⟩ <;>
    first | exact BitVec.toNat_zero | exact BitVec.toInt_zero

theorem default_array (n : Usize) (d : core.default.Default α) (x : α) (h : d.default = ok x) :
    Does (core.default.DefaultArray.default n d) (·.val) (some (List.replicate n.val x)) ∧
    (core.default.DefaultArray n d).default = core.default.DefaultArray.default n d ∧
    Does (core.default.DefaultArrayEmpty.default α) (·.val) (some []) ∧
    (core.default.DefaultArrayEmpty α).default = core.default.DefaultArrayEmpty.default α := by
  refine ⟨⟨Array.repeat n x, by simp [core.default.DefaultArray.default, h], by simp⟩, rfl, ⟨_, rfl, by simp⟩, rfl⟩

/-! ## Formatting: nothing is written, and no error is reported -/

theorem write_str (f : core.fmt.Formatter) (s : Str) : core.fmt.Formatter.write_str f s = ok (.Ok (), f) := rfl

/-- What derive(Debug) calls. -/
theorem debug_silent (f : core.fmt.Formatter) (s : Str) (d : Dyn fun t => core.fmt.Debug t) (i : core.fmt.Debug α) (x : α) :
    core.fmt.Formatter.debug_tuple_field1_finish f s d = ok (.Ok (), f) ∧
    core.fmt.Formatter.debug_struct_field1_finish f s s d = ok (.Ok (), f) ∧
    core.fmt.Formatter.debug_struct_field2_finish f s s d s d = ok (.Ok (), f) ∧
    core.fmt.Formatter.debug_struct_field3_finish f s s d s d s d = ok (.Ok (), f) ∧
    core.fmt.Formatter.debug_struct_field4_finish f s s d s d s d s d = ok (.Ok (), f) ∧
    core.fmt.Formatter.debug_struct_field5_finish f s s d s d s d s d s d = ok (.Ok (), f) ∧
    core.fmt.DebugShared i = i ∧ core.fmt.DebugShared.fmt i x f = i.fmt x f ∧
    (∀ x, (core.fmt.DebugU8).fmt x f = ok (.Ok (), f)) ∧
    (∀ x, (core.fmt.DebugU16).fmt x f = ok (.Ok (), f)) ∧
    (∀ x, (core.fmt.DebugU32).fmt x f = ok (.Ok (), f)) ∧
    (∀ x, (core.fmt.DebugU64).fmt x f = ok (.Ok (), f)) ∧
    (∀ x, (core.fmt.DebugU128).fmt x f = ok (.Ok (), f)) ∧
    (∀ x, (core.fmt.DebugUsize).fmt x f = ok (.Ok (), f)) ∧
    (∀ x, (core.fmt.DebugI8).fmt x f = ok (.Ok (), f)) ∧
    (∀ x, (core.fmt.DebugI16).fmt x f = ok (.Ok (), f)) ∧
    (∀ x, (core.fmt.DebugI32).fmt x f = ok (.Ok (), f)) ∧
    (∀ x, (core.fmt.DebugI64).fmt x f = ok (.Ok (), f)) ∧
    (∀ x, (core.fmt.DebugI128).fmt x f = ok (.Ok (), f)) ∧
    (∀ x, (core.fmt.DebugIsize).fmt x f = ok (.Ok (), f)) ∧
    (∀ x, (core.fmt.DebugBool).fmt x f = ok (.Ok (), f)) ∧
    (∀ x, (core.fmt.DebugUnit).fmt x f = ok (.Ok (), f)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## mem -/

/-- The new values of the two places. -/
theorem mem_swap (a b : α) : core.mem.swap a b = (b, a) := rfl
/-- The value returned and the new value of the place. -/
theorem mem_replace (place new : α) : core.mem.replace place new = (place, new) := rfl

/-! ## Conversions -/

theorem into_from (f : core.convert.From β α) (x : α) :
    core.convert.IntoFrom.into f x = f.from x ∧ (core.convert.IntoFrom f).into x = f.from x := ⟨rfl, rfl⟩
theorem from_same (x : α) : core.convert.FromSame.from x = x ∧ (core.convert.FromSame α).from x = ok x := ⟨rfl, rfl⟩
theorem try_into (f : core.convert.TryFrom β α ε) (x : α) :
    core.convert.TryInto.Blanket.try_into f x = f.try_from x ∧ (core.convert.TryInto.Blanket f).try_into x = f.try_from x ∧
    core.convert.TryIntoFrom.try_into f x = f.try_from x ∧ (core.convert.TryIntoFrom f).try_into x = f.try_from x :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Option and Result -/

theorem option_unwrap (x : Option α) (s : Str) :
    Does (core.option.Option.unwrap x) id x ∧ Does (core.option.Option.expect x s) id x := by
  cases x <;> simp [Does, core.option.Option.unwrap, core.option.Option.expect]

theorem option_pure (x : Option α) (d : α) (e : ε) :
    core.option.Option.is_some x = x.isSome ∧ core.option.Option.is_none x = !x.isSome ∧
    core.option.Option.unwrap_or x d = x.getD d ∧ core.option.Option.take x = (x, none) ∧
    core.option.Option.ok_or x e = ok (match x with | some v => .Ok v | none => .Err e) := by
  cases x <;> simp

theorem result_map_err (c : core.ops.function.FnOnce φ ε β) (f : φ) (x : α) (e : ε) :
    core.result.Result.map_err c (.Ok x) f = ok (.Ok x) ∧
    core.result.Result.map_err (T := α) c (.Err e) f = (do let e' ← c.call_once f e; ok (.Err e')) := ⟨rfl, rfl⟩

theorem result_unwrap (d : core.fmt.Debug ε) (x : α) (e : ε) (s : Str) :
    Does (core.result.Result.unwrap d (.Ok x)) id (some x) ∧ Does (core.result.Result.unwrap (T := α) d (.Err e)) id none ∧
    Does (core.result.Result.expect d (.Ok x) s) id (some x) ∧ Does (core.result.Result.expect (T := α) d (.Err e) s) id none := by
  simp [Does, core.result.Result.unwrap, core.result.Result.expect]

theorem result_unwrap_mut (d : core.fmt.Debug ε) (x : α) (e : ε) :
    core.result.Result.unwrap.mut d (.Ok x) = ok (x, .Ok) ∧ Does (core.result.Result.unwrap.mut (T := α) d (.Err e)) id none :=
  ⟨rfl, _, rfl⟩

theorem result_is_ok (x : α) (e : ε) :
    core.result.Result.is_ok (E := ε) (.Ok x) = ok true ∧ core.result.Result.is_ok (T := α) (.Err e) = ok false := ⟨rfl, rfl⟩

/-- The operator ?: Ok continues; Err leaves with the error converted by From. -/
theorem result_try (f : core.convert.From φ ε) (x : α) (e : ε) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok x) = ok (.Continue x) ∧
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err e) = ok (.Break (.Err e)) ∧
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual β f (.Err e) =
      (do let e' ← f.from e; ok (.Err e')) := ⟨rfl, rfl, rfl⟩

end Lib
