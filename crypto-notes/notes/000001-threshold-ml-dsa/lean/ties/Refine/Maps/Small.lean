import Refine.Maps.Keep
import Rust.Std.Extra.OptionMore
import Rust.Std.Extra.Narrowing
import Rust.Std.Extra.Numbers
import Rust.Std.Extra.SliceEnds
import Rust.Std.Extra.ArcSlice
import Rust.Std.Extra.ArcEq
/-! # Options, numbers, ends of slices, concat, Cow, Arc and equality -/
open Aeneas Aeneas.Std Result Aeneas.Std.WP
namespace Refine.Maps
open Rust

variable {T U F A : Type}

/-! ## != by the provided method, and == and clone on composite types -/
@[step] theorem ne_default_spec (i : core.cmp.PartialEq T T) [h : Same i] (x y : T) :
    core.cmp.PartialEq.ne.trait_default i x y ⦃ r => r = true ↔ x ≠ y ⦄ := by
  obtain ⟨c, e, hc⟩ := h.eq x y
  cases c <;> simp_all [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
theorem same_of_spec (i : core.cmp.PartialEq T T) (h : ∀ a b, i.eq a b ⦃ r => r = true ↔ a = b ⦄) : Same i :=
  ⟨fun a b => by obtain ⟨c, e, hc⟩ := spec_imp_exists (h a b); exact ⟨c, e, hc⟩⟩
theorem Same.spec (i : core.cmp.PartialEq T T) [h : Same i] (a b : T) : i.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  obtain ⟨c, e, hc⟩ := h.eq a b; simpa [e] using hc
theorem option_same_spec (i : core.cmp.PartialEq T T) [Same i] (a b : Option T) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq i a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  exact Same.spec i _ _
theorem option_partial_cmp {κ} [Keyed T κ] [LinearOrder κ] (o : core.cmp.PartialOrd T T) [PCmp o] (a b : Option T) :
    core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp o a b = ok (some (rank (key a) (key b))) := by
  cases a <;> cases b <;> rw [core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp]
  · simp
  · exact congrArg (fun c => ok (some c)) (rank_lt (WithBot.bot_lt_coe _)).symm
  · exact congrArg (fun c => ok (some c)) (rank_gt (WithBot.bot_lt_coe _)).symm
  · rw [partial_cmp_eq o]; exact congrArg (fun c => ok (some c)) (rank_some _ _).symm
theorem pair_partial_cmp {κ μ} [Keyed T κ] [LinearOrder κ] [Keyed U μ] [LinearOrder μ] (i : core.cmp.PartialOrd T T)
    (j : core.cmp.PartialOrd U U) [PCmp i] [PCmp j] (a b : T × U) :
    Pair.Insts.CoreCmpPartialOrdPair.partial_cmp i j a b = ok (some (rank (key a) (key b))) := by
  rw [Pair.Insts.CoreCmpPartialOrdPair.partial_cmp, partial_cmp_eq i, key_pair, key_pair, rank_lex]
  cases e : rank (key a.1) (key b.1) <;> simp [partial_cmp_eq j]
theorem slice_clone_eq (i : core.clone.Clone T) [Copies i] (s : Slice T) : Slice.clone i.clone s = ok s := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := s) fun x _ => clone_eq i x)
  exact e
theorem vec_clone_eq (i : core.clone.Clone T) [Copies i] (v : alloc.vec.Vec T) : alloc.vec.CloneVec.clone i v = ok v := by
  simp [alloc.vec.CloneVec.clone, slice_clone_eq]
theorem to_vec_eq' (i : core.clone.Clone T) [Copies i] (s : Slice T) : alloc.slice.Slice.to_vec i s = ok ⟨s⟩ := by
  simp [alloc.slice.Slice.to_vec, slice_clone_eq]
theorem option_clone_eq (i : core.clone.Clone T) [Copies i] (a : Option T) :
    core.option.Option.Insts.CoreCloneClone.clone i a = ok a := by
  cases a <;> simp [core.option.Option.Insts.CoreCloneClone.clone, clone_eq i]

/-! ## Option -/
@[step] theorem or_spec (a b : Option T) : core.option.Option.or a b ⦃ r => r = a.or b ⦄ := by
  cases a <;> simp [core.option.Option.or]
@[step] theorem and_spec (a : Option T) (b : Option U) : core.option.Option.and a b ⦃ r => r = a.bind fun _ => b ⦄ := by
  cases a <;> simp [core.option.Option.and]
@[step] theorem zip_spec (a : Option T) (b : Option U) :
    core.option.Option.zip a b ⦃ r => r = a.bind fun x => b.map fun y => (x, y) ⦄ := by
  cases a <;> cases b <;> simp [core.option.Option.zip]
@[step] theorem option_insert_spec (a : Option T) (x : T) :
    core.option.Option.insert a x ⦃ r back => r = x ∧ back = some ⦄ := by simp [core.option.Option.insert]
@[step] theorem get_or_insert_spec (a : Option T) (x : T) :
    core.option.Option.get_or_insert a x ⦃ r back => r = a.getD x ∧ back = some ⦄ := by
  simp [core.option.Option.get_or_insert]
@[step] theorem replace_spec (a : Option T) (x : T) :
    core.option.Option.replace a x ⦃ r a' => r = a ∧ a' = some x ⦄ := by simp [core.option.Option.replace]
@[step] theorem copied_spec (i : core.marker.Copy T) (a : Option T) :
    core.option.OptionShared0T.copied i a ⦃ r => r = a ⦄ := (spec_ok _).2 rfl
@[step] theorem cloned_spec (i : core.clone.Clone T) [Copies i] (a : Option T) :
    core.option.OptionShared0T.cloned i a ⦃ r => r = a ⦄ := by
  cases a <;> simp [core.option.OptionShared0T.cloned, clone_eq i]
@[step] theorem flatten_spec (a : Option (Option T)) : core.option.OptionOption.flatten a ⦃ r => r = a.join ⦄ := by
  cases a <;> simp [core.option.OptionOption.flatten]
@[step] theorem option_as_ref_spec (a : Option T) : core.option.Option.as_ref a ⦃ r => r = a ⦄ := (spec_ok _).2 rfl
@[step] theorem then_some_spec (b : Bool) (x : T) : core.bool.Bool.then_some b x ⦃ r => r = if b then some x else none ⦄ :=
  (spec_ok _).2 rfl
theorem is_none_or_spec (i : core.ops.function.FnOnce F T Bool) (a : Option T) (f : F) (p : T → Bool)
    (h : ∀ x ∈ a, i.call_once f x = ok (p x)) : core.option.Option.is_none_or i a f ⦃ r => r = a.all p ⦄ := by
  cases a <;> simp_all [core.option.Option.is_none_or]
theorem is_some_and_spec (i : core.ops.function.FnOnce F T Bool) (a : Option T) (f : F) (p : T → Bool)
    (h : ∀ x ∈ a, i.call_once f x = ok (p x)) : core.option.Option.is_some_and i a f ⦃ r => r = a.any p ⦄ := by
  cases a <;> simp_all [core.option.Option.is_some_and]

/-! ## Numbers -/
theorem tryFrom_spec {s : UScalarTy} (t : UScalarTy) (x : UScalar s) : core.num.tryFromUScalar t x ⦃ r =>
    (∀ y, r = .Ok y → y.val = x.val) ∧ ∀ e, r = .Err e → UScalar.max t < x.val ⦄ := by
  unfold core.num.tryFromUScalar
  split_ifs with h
  · refine (spec_ok _).2 ⟨fun y e => ?_, fun _ e => by cases e⟩
    cases e
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by rw [UScalar.max] at h; have := Nat.two_pow_pos t.numBits; omega)
  · exact (spec_ok _).2 ⟨fun _ e => (by cases e), fun _ _ => by simpa using h⟩
@[step] theorem usize_from_u64_spec (x : U64) : Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x ⦃ r =>
    (∀ y, r = .Ok y → y.val = x.val) ∧ ∀ e, r = .Err e → UScalar.max .Usize < x.val ⦄ := tryFrom_spec _ x
@[step] theorem u64_from_usize_spec (x : Usize) : U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x ⦃ r =>
    (∀ y, r = .Ok y → y.val = x.val) ∧ ∀ e, r = .Err e → UScalar.max .U64 < x.val ⦄ := tryFrom_spec _ x
@[step] theorem u32_from_u64_spec (x : U64) : U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from x ⦃ r =>
    (∀ y, r = .Ok y → y.val = x.val) ∧ ∀ e, r = .Err e → UScalar.max .U32 < x.val ⦄ := tryFrom_spec _ x
@[step] theorem u16_from_u64_spec (x : U64) : U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from x ⦃ r =>
    (∀ y, r = .Ok y → y.val = x.val) ∧ ∀ e, r = .Err e → UScalar.max .U16 < x.val ⦄ := tryFrom_spec _ x
@[step] theorem u8_from_u64_spec (x : U64) : U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from x ⦃ r =>
    (∀ y, r = .Ok y → y.val = x.val) ∧ ∀ e, r = .Err e → UScalar.max .U8 < x.val ⦄ := tryFrom_spec _ x
@[step] theorem u16_from_usize_spec (x : Usize) : U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x ⦃ r =>
    (∀ y, r = .Ok y → y.val = x.val) ∧ ∀ e, r = .Err e → UScalar.max .U16 < x.val ⦄ := tryFrom_spec _ x
@[step] theorem u64_from_u128_spec (x : U128) : U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x ⦃ r =>
    (∀ y, r = .Ok y → y.val = x.val) ∧ ∀ e, r = .Err e → UScalar.max .U64 < x.val ⦄ := tryFrom_spec _ x
@[step] theorem u16_from_u32_spec (x : U32) : U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from x ⦃ r =>
    (∀ y, r = .Ok y → y.val = x.val) ∧ ∀ e, r = .Err e → UScalar.max .U16 < x.val ⦄ := tryFrom_spec _ x
@[step] theorem u8_from_u32_spec (x : U32) : U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from x ⦃ r =>
    (∀ y, r = .Ok y → y.val = x.val) ∧ ∀ e, r = .Err e → UScalar.max .U8 < x.val ⦄ := tryFrom_spec _ x
@[step] theorem u8_from_u16_spec (x : U16) : U8.Insts.CoreConvertTryFromU16TryFromIntError.try_from x ⦃ r =>
    (∀ y, r = .Ok y → y.val = x.val) ∧ ∀ e, r = .Err e → UScalar.max .U8 < x.val ⦄ := tryFrom_spec _ x
@[step] theorem u64_saturating_mul_spec (x y : U64) :
    core.num.U64.saturating_mul x y ⦃ r => r.val = min (x.val * y.val) U64.max ⦄ := (spec_ok _).2 (by
  show min (x.val * y.val) U64.max % 2 ^ UScalarTy.U64.numBits = _
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (min_le_right ..) (by scalar_tac)))
@[step] theorem usize_saturating_mul_spec (x y : Usize) :
    core.num.Usize.saturating_mul x y ⦃ r => r.val = min (x.val * y.val) Usize.max ⦄ := (spec_ok _).2 (by
  show min (x.val * y.val) Usize.max % 2 ^ UScalarTy.Usize.numBits = _
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (min_le_right ..) (by scalar_tac)))
@[step] theorem u32_saturating_mul_spec (x y : U32) :
    core.num.U32.saturating_mul x y ⦃ r => r.val = min (x.val * y.val) U32.max ⦄ := (spec_ok _).2 (by
  show min (x.val * y.val) U32.max % 2 ^ UScalarTy.U32.numBits = _
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (min_le_right ..) (by scalar_tac)))
@[step] theorem u64_abs_diff_spec (x y : U64) :
    core.num.U64.abs_diff x y ⦃ r => r.val = x.val - y.val + (y.val - x.val) ⦄ := (spec_ok _).2 (by
  show (x.val - y.val + (y.val - x.val)) % 2 ^ UScalarTy.U64.numBits = _
  have := x.hBounds; have := y.hBounds
  exact Nat.mod_eq_of_lt (by omega))
@[step] theorem usize_abs_diff_spec (x y : Usize) :
    core.num.Usize.abs_diff x y ⦃ r => r.val = x.val - y.val + (y.val - x.val) ⦄ := (spec_ok _).2 (by
  show (x.val - y.val + (y.val - x.val)) % 2 ^ UScalarTy.Usize.numBits = _
  have := x.hBounds; have := y.hBounds
  exact Nat.mod_eq_of_lt (by omega))
@[step] theorem u64_div_ceil_spec (x y : U64) (hy : 0 < y.val) :
    core.num.U64.div_ceil x y ⦃ r => r.val = (x.val + y.val - 1) / y.val ⦄ := by
  exact Rust.roundUp_spec x y hy

/-! ## Slices -/
@[step] theorem first_spec (s : Slice T) : core.slice.Slice.first s ⦃ r => r = s.val.head? ⦄ := (spec_ok _).2 rfl
@[step] theorem last_spec (s : Slice T) : core.slice.Slice.last s ⦃ r => r = s.val.getLast? ⦄ := (spec_ok _).2 rfl
@[step] theorem first_mut_spec (s : Slice T) : core.slice.Slice.first_mut s ⦃ r back =>
    r = s.val.head? ∧ (∀ y, (back (some y)).val = s.val.set 0 y) ∧ back none = s ⦄ := by
  simp [core.slice.Slice.first_mut, core.slice.Slice.lend, List.head?_eq_getElem?]
@[step] theorem last_mut_spec (s : Slice T) : core.slice.Slice.last_mut s ⦃ r back =>
    r = s.val.getLast? ∧ (∀ y, (back (some y)).val = s.val.set (s.val.length - 1) y) ∧ back none = s ⦄ := by
  simp [core.slice.Slice.last_mut, core.slice.Slice.lend, List.getLast?_eq_getElem?]
@[step] theorem split_last_spec (s : Slice T) : core.slice.Slice.split_last s ⦃ r =>
    r.map (fun p => (p.1, p.2.val)) = s.val.getLast?.map fun x => (x, s.val.dropLast) ⦄ := by
  simp [core.slice.Slice.split_last, List.dropLast_eq_take, Function.comp_def]
@[step] theorem first_chunk_spec (N : Usize) (s : Slice T) : core.slice.Slice.first_chunk N s ⦃ r =>
    r.map (·.val) = if N.val ≤ s.val.length then some (s.val.take N.val) else none ⦄ := by
  by_cases h : N.val ≤ s.val.length <;> simp [core.slice.Slice.first_chunk, h]
@[step] theorem last_chunk_spec (N : Usize) (s : Slice T) : core.slice.Slice.last_chunk N s ⦃ r =>
    r.map (·.val) = if N.val ≤ s.val.length then some (s.val.drop (s.val.length - N.val)) else none ⦄ := by
  by_cases h : N.val ≤ s.val.length <;> simp [core.slice.Slice.last_chunk, h]
@[step] theorem split_last_chunk_spec (N : Usize) (s : Slice T) : core.slice.Slice.split_last_chunk N s ⦃ r =>
    r.map (fun p => (p.1.val, p.2.val)) = if N.val ≤ s.val.length then
      some (s.val.take (s.val.length - N.val), s.val.drop (s.val.length - N.val)) else none ⦄ := by
  by_cases h : N.val ≤ s.val.length <;> simp [core.slice.Slice.split_last_chunk, h]
@[step] theorem starts_with_spec (i : core.cmp.PartialEq T T) [Same i] (s p : Slice T) :
    core.slice.Slice.starts_with i s p ⦃ r => r = true ↔ p.val <+: s.val ⦄ := by
  unfold core.slice.Slice.starts_with
  split_ifs with h
  · exact spec_mono (listEq_spec i _ _) fun r hr => by rw [hr, List.prefix_iff_eq_take]
  · simpa using fun e : p.val <+: s.val => h e.length_le
@[step] theorem ends_with_spec (i : core.cmp.PartialEq T T) [Same i] (s p : Slice T) :
    core.slice.Slice.ends_with i s p ⦃ r => r = true ↔ p.val <:+ s.val ⦄ := by
  unfold core.slice.Slice.ends_with
  split_ifs with h
  · exact spec_mono (listEq_spec i _ _) fun r hr => by rw [hr, List.suffix_iff_eq_drop]
  · simpa using fun e : p.val <:+ s.val => h e.length_le
@[step] theorem strip_prefix_spec (i : core.cmp.PartialEq T T) [Same i] (s p : Slice T) :
    core.slice.Slice.strip_prefix ⟨Slice.Insts.CoreSliceSlicePattern.as_slice⟩ i s p ⦃ r =>
      (r.isSome ↔ p.val <+: s.val) ∧ ∀ t ∈ r, t.val = s.val.drop p.val.length ⦄ := by
  simp only [core.slice.Slice.strip_prefix, Slice.Insts.CoreSliceSlicePattern.as_slice, bind_tc_ok]
  split_ifs with h
  · refine spec_bind (listEq_spec i _ _) fun b hb => (spec_ok _).2 ?_
    cases b <;> simp_all [List.prefix_iff_eq_take, @eq_comm _ p.val, List.take_of_length_le]
  · simpa using fun e : p.val <+: s.val => h e.length_le
theorem joined_eq (c : core.clone.Clone T) [Copies c] (bo : core.borrow.Borrow U (Slice T)) (g : U → List T)
    (h : ∀ x, ∃ s, bo.borrow x = ok s ∧ s.val = g x) : ∀ l : List U, alloc.slice.joined c bo l = ok (l.flatMap g)
  | [] => rfl
  | x :: l => by
    obtain ⟨s, e, hs⟩ := h x
    simp [alloc.slice.joined, e, slice_clone_eq, joined_eq c bo g h l, hs]
theorem concat_spec (c : core.clone.Clone T) [Copies c] (bo : core.borrow.Borrow U (Slice T)) (g : U → List T)
    (h : ∀ x, ∃ s, bo.borrow x = ok s ∧ s.val = g x) (s : Slice U) (hl : (s.val.flatMap g).length ≤ Usize.max) :
    alloc.slice.Slice.concat (Item := T) ⟨Slice.Insts.AllocSliceConcatTVec.concat c bo⟩ s ⦃ r => r.val = s.val.flatMap g ⦄ := by
  simp only [alloc.slice.Slice.concat, Slice.Insts.AllocSliceConcatTVec.concat, joined_eq c bo g h, bind_tc_ok, dif_pos hl]
  simp
/-- concat of slices given by reference. -/
@[step] theorem concat_slices_spec (c : core.clone.Clone T) [Copies c] (s : Slice (Slice T))
    (hl : (s.val.flatMap (·.val)).length ≤ Usize.max) :
    alloc.slice.Slice.concat (Item := T) ⟨Slice.Insts.AllocSliceConcatTVec.concat c ⟨Shared0T.Insts.CoreBorrowBorrow.borrow⟩⟩ s
      ⦃ r => r.val = s.val.flatMap (·.val) ⦄ := concat_spec c _ _ (fun x => ⟨x, rfl, rfl⟩) s hl

/-! ## Arc -/
@[step] theorem arc_new_spec (x : T) : alloc.sync.Arc.new x ⦃ r => r.val = x ⦄ := (spec_ok _).2 rfl
@[step] theorem arc_from_spec (x : T) : alloc.sync.Arc.Insts.CoreConvertFrom.from x ⦃ r => r.val = x ⦄ := (spec_ok _).2 rfl
@[step] theorem arc_deref_spec (x : alloc.sync.Arc T) : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref A x ⦃ r => r = x.val ⦄ :=
  (spec_ok _).2 rfl
@[step] theorem arc_as_ref_spec (x : alloc.sync.Arc T) : alloc.sync.Arc.Insts.CoreConvertAsRef.as_ref A x ⦃ r => r = x.val ⦄ :=
  (spec_ok _).2 rfl
@[step] theorem arc_clone_spec (c : core.alloc.AllocatorClone A) (x : alloc.sync.Arc T) :
    alloc.sync.Arc.Insts.CoreCloneClone.clone c x ⦃ r => r = x ⦄ := (spec_ok _).2 rfl

end Refine.Maps
