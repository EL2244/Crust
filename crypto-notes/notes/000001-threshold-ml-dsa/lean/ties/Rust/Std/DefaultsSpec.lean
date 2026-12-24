import Aeneas
import Rust.Std.Defaults
open Aeneas Aeneas.Std Result

/-- The provided `Ord::max` agrees with the library's `max` on `u8`. -/
@[step]
theorem core.cmp.Ord.max.trait_default_U8.spec (x y : U8) :
    core.cmp.Ord.max.trait_default core.cmp.OrdU8 x y
    ⦃ r => r = core.cmp.impls.OrdU8.max x y ⦄ := by
  simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
    core.cmp.impls.OrdU8.max, core.cmp.impls.PartialOrdU8.lt]
  split_ifs <;> simp [WP.spec_ok]

/-- The provided `Ord::max` agrees with the library's `max` on `u16`. -/
@[step]
theorem core.cmp.Ord.max.trait_default_U16.spec (x y : U16) :
    core.cmp.Ord.max.trait_default core.cmp.OrdU16 x y
    ⦃ r => r = core.cmp.impls.OrdU16.max x y ⦄ := by
  simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
    core.cmp.impls.OrdU16.max, core.cmp.impls.PartialOrdU16.lt]
  split_ifs <;> simp [WP.spec_ok]

/-- The provided `Ord::max` agrees with the library's `max` on `u32`. -/
@[step]
theorem core.cmp.Ord.max.trait_default_U32.spec (x y : U32) :
    core.cmp.Ord.max.trait_default core.cmp.OrdU32 x y
    ⦃ r => r = core.cmp.impls.OrdU32.max x y ⦄ := by
  simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
    core.cmp.impls.OrdU32.max, core.cmp.impls.PartialOrdU32.lt]
  split_ifs <;> simp [WP.spec_ok]

/-- The provided `Ord::max` agrees with the library's `max` on `u64`. -/
@[step]
theorem core.cmp.Ord.max.trait_default_U64.spec (x y : U64) :
    core.cmp.Ord.max.trait_default core.cmp.OrdU64 x y
    ⦃ r => r = core.cmp.impls.OrdU64.max x y ⦄ := by
  simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
    core.cmp.impls.OrdU64.max, core.cmp.impls.PartialOrdU64.lt]
  split_ifs <;> simp [WP.spec_ok]

/-- The provided `Ord::max` agrees with the library's `max` on `u128`. -/
@[step]
theorem core.cmp.Ord.max.trait_default_U128.spec (x y : U128) :
    core.cmp.Ord.max.trait_default core.cmp.OrdU128 x y
    ⦃ r => r = core.cmp.impls.OrdU128.max x y ⦄ := by
  simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
    core.cmp.impls.OrdU128.max, core.cmp.impls.PartialOrdU128.lt]
  split_ifs <;> simp [WP.spec_ok]

/-- The provided `Ord::max` agrees with the library's `max` on `usize`. -/
@[step]
theorem core.cmp.Ord.max.trait_default_Usize.spec (x y : Usize) :
    core.cmp.Ord.max.trait_default core.cmp.OrdUsize x y
    ⦃ r => r = core.cmp.impls.OrdUsize.max x y ⦄ := by
  simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
    core.cmp.impls.OrdUsize.max, core.cmp.impls.PartialOrdUsize.lt]
  split_ifs <;> simp [WP.spec_ok]

/-- The provided `Ord::max` agrees with the library's `max` on `i8`. -/
@[step]
theorem core.cmp.Ord.max.trait_default_I8.spec (x y : I8) :
    core.cmp.Ord.max.trait_default core.cmp.OrdI8 x y
    ⦃ r => r = core.cmp.impls.OrdI8.max x y ⦄ := by
  simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
    core.cmp.impls.OrdI8.max, core.cmp.impls.PartialOrdI8.lt]
  split_ifs <;> simp [WP.spec_ok]

/-- The provided `Ord::max` agrees with the library's `max` on `i16`. -/
@[step]
theorem core.cmp.Ord.max.trait_default_I16.spec (x y : I16) :
    core.cmp.Ord.max.trait_default core.cmp.OrdI16 x y
    ⦃ r => r = core.cmp.impls.OrdI16.max x y ⦄ := by
  simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
    core.cmp.impls.OrdI16.max, core.cmp.impls.PartialOrdI16.lt]
  split_ifs <;> simp [WP.spec_ok]

/-- The provided `Ord::max` agrees with the library's `max` on `i32`. -/
@[step]
theorem core.cmp.Ord.max.trait_default_I32.spec (x y : I32) :
    core.cmp.Ord.max.trait_default core.cmp.OrdI32 x y
    ⦃ r => r = core.cmp.impls.OrdI32.max x y ⦄ := by
  simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
    core.cmp.impls.OrdI32.max, core.cmp.impls.PartialOrdI32.lt]
  split_ifs <;> simp [WP.spec_ok]

/-- The provided `Ord::max` agrees with the library's `max` on `i64`. -/
@[step]
theorem core.cmp.Ord.max.trait_default_I64.spec (x y : I64) :
    core.cmp.Ord.max.trait_default core.cmp.OrdI64 x y
    ⦃ r => r = core.cmp.impls.OrdI64.max x y ⦄ := by
  simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
    core.cmp.impls.OrdI64.max, core.cmp.impls.PartialOrdI64.lt]
  split_ifs <;> simp [WP.spec_ok]

/-- The provided `Ord::max` agrees with the library's `max` on `i128`. -/
@[step]
theorem core.cmp.Ord.max.trait_default_I128.spec (x y : I128) :
    core.cmp.Ord.max.trait_default core.cmp.OrdI128 x y
    ⦃ r => r = core.cmp.impls.OrdI128.max x y ⦄ := by
  simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
    core.cmp.impls.OrdI128.max, core.cmp.impls.PartialOrdI128.lt]
  split_ifs <;> simp [WP.spec_ok]

/-- The provided `Ord::max` agrees with the library's `max` on `isize`. -/
@[step]
theorem core.cmp.Ord.max.trait_default_Isize.spec (x y : Isize) :
    core.cmp.Ord.max.trait_default core.cmp.OrdIsize x y
    ⦃ r => r = core.cmp.impls.OrdIsize.max x y ⦄ := by
  simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
    core.cmp.impls.OrdIsize.max, core.cmp.impls.PartialOrdIsize.lt]
  split_ifs <;> simp [WP.spec_ok]

/-- `split_first` gives `None` only on an empty slice, and otherwise its head and its tail. -/
@[step]
theorem core.slice.Slice.split_first_spec {T : Type} (s : Slice T) :
    core.slice.Slice.split_first s ⦃ r =>
      match r with
      | none => s.val = []
      | some (x, rest) => s.val = x :: rest.val ⦄ := by
  unfold core.slice.Slice.split_first
  split <;> simp [*]

/-- `split_at_checked` gives `None` only past the end, and otherwise the first `n` elements and the rest. -/
@[step]
theorem core.slice.Slice.split_at_checked_spec {T : Type} (s : Slice T) (n : Usize) :
    core.slice.Slice.split_at_checked s n ⦃ r =>
      match r with
      | none => s.length < n.val
      | some (front, back) =>
        n.val ≤ s.length ∧ front.val = s.val.take n.val ∧ back.val = s.val.drop n.val ⦄ := by
  unfold core.slice.Slice.split_at_checked core.slice.Slice.split_at
  by_cases h : n.val ≤ s.length
  · simp [h, List.splitAt_eq]
  · simp [h]; simpa using h
