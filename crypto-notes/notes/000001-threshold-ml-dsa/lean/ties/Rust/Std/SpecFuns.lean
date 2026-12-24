import Rust.Std.Funs
import Rust.Std.Bytes
/-! # The values of the models, and of the library calls on bytes and vectors that proofs meet most

Lemmas marked step serve the tactic of that name. The lemmas on equality take an equality of the items that answers as
Lean's does, as that of integers and bytes does. -/
open Aeneas Aeneas.Std Result Aeneas.Std.WP

namespace Rust
variable {T : Type}
theorem u32_mk_val (n : Nat) (h : n < 2 ^ 32) : (⟨BitVec.ofNat 32 n⟩ : U32).val = n := by
  show (BitVec.ofNat 32 n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
theorem usize_mk_val (n : Nat) (h : n ≤ Usize.max) : (⟨BitVec.ofNat _ n⟩ : Usize).val = n := by
  show (BitVec.ofNat _ n).toNat = n
  have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
    have := Nat.one_le_two_pow (n := UScalarTy.Usize.numBits)
    simp only [Usize.max, Usize.numBits, UScalarTy.numBits] at *
    omega
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
/-! ## Vectors -/
@[step] theorem extend_spec (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) fun _ _ => rfl)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i h'; rw [Result.match.isOk, e, Result.ok.injEq] at h'; subst h'; simp
  all_goals simp_all
theorem to_vec_eq (s : Slice U8) : alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok ⟨s⟩ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s fun _ _ => rfl)
  exact e
@[simp] theorem vec_mk_val (s : Slice T) : (⟨s⟩ : alloc.vec.Vec T).val = s.val := rfl
@[simp] theorem deref_val (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
theorem usize_big : 2 ^ 32 - 1 ≤ Usize.max := by have := Usize.bounds_eq; scalar_tac

/-! ## Tests of equality -/
theorem array_eq {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a.to_slice b.to_slice
    fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  rw [← e', ← e]
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
theorem array_ne {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (a ≠ b)) := by
  simp [core.array.equality.PartialEqArray.ne, array_eq]
theorem slice_eq (a b : Slice U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
    fun x y => by simp)
  rw [e, Bool.eq_iff_iff.2 (h.trans ((Slice.eq_iff a b).trans decide_eq_true_iff.symm))]
/-- contains, for a test of equality that decides it. -/
theorem contains_eq [DecidableEq T] (inst : core.cmp.PartialEq T T) (h : ∀ x y, inst.eq x y = ok (decide (x = y)))
    (s : Slice T) (x : T) : core.slice.Slice.contains inst s x = ok (decide (x ∈ s.val)) := by
  unfold core.slice.Slice.contains
  induction s.val with
  | nil => rfl
  | cons y l ih => by_cases e : x = y <;> simp [List.anyM, h, e, ih] <;> rfl
theorem contains_u16 (s : Slice U16) (x : U16) : core.slice.Slice.contains core.cmp.PartialEqU16 s x = ok (decide (x ∈ s.val)) := by
  convert contains_eq core.cmp.PartialEqU16 (fun x y => by simp [core.cmp.impls.PartialEqU16.eq]) s x

/-! ## Inclusive ranges -/
theorem contains_u8 (a b x : U8) : core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU8 core.cmp.PartialOrdU8
    core.cmp.PartialOrdU8 ⟨a, b, false⟩ x = ok (decide (a.val ≤ x.val ∧ x.val ≤ b.val)) := by
  by_cases h : a.val ≤ x.val <;> simp [core.ops.range.RangeInclusive.contains, core.cmp.impls.PartialOrdU8.le, h]
theorem contains_u16' (a b x : U16) : core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU16 core.cmp.PartialOrdU16
    core.cmp.PartialOrdU16 ⟨a, b, false⟩ x = ok (decide (a.val ≤ x.val ∧ x.val ≤ b.val)) := by
  by_cases h : a.val ≤ x.val <;> simp [core.ops.range.RangeInclusive.contains, core.cmp.impls.PartialOrdU16.le, h]
theorem contains_usize (a b x : Usize) : core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
    core.cmp.PartialOrdUsize ⟨a, b, false⟩ x = ok (decide (a.val ≤ x.val ∧ x.val ≤ b.val)) := by
  by_cases h : a.val ≤ x.val <;> simp [core.ops.range.RangeInclusive.contains, core.cmp.impls.PartialOrdUsize.le, h]
theorem usize_small : Usize.max < 2 ^ 64 := by have := Usize.bounds_eq; scalar_tac
@[simp] theorem with_capacity_val (n : Usize) : (alloc.vec.Vec.with_capacity T n).val = [] := rfl
theorem to_slice_val {N : Usize} (a : Array T N) : a.to_slice.val = a.val := by simp
@[step] theorem to_vec_spec (s : Slice U8) : alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s fun _ _ => rfl)
  simp [e]
theorem vec_clone (v : alloc.vec.Vec U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem array_clone {N : Usize} (a : Array U8 N) : core.array.CloneArray.clone core.clone.CloneU8 a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 a fun _ _ => rfl)
  exact e
/-- extend_from_slice for any type whose clone is the identity. -/
theorem extend_spec' (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) (s : Slice T)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice inst v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := s) fun x _ => hc x)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i h'; rw [Result.match.isOk, e, Result.ok.injEq] at h'; subst h'; simp
  all_goals simp_all
/-- != where a type gives == alone. -/
theorem ne_of_eq {U : Type} (inst : core.cmp.PartialEq T U) {a : T} {b : U} {c : Bool} (h : inst.eq a b = ok c) :
    core.cmp.PartialEq.ne.trait_default inst a b = ok (!c) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, h]

/-! ## Words as numbers -/
theorem vec_len_val (v : alloc.vec.Vec T) : (alloc.vec.Vec.len v).val = v.val.length := by simp
theorem usize_cast_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by have := usize_small; scalar_tac
/-- The tests on words as tests on numbers, and the lengths of lists, for simp before omega. -/
theorem nums : (∀ {ty} (x y : UScalar ty), x > y ↔ y.val < x.val) ∧ (∀ {ty} (x y : UScalar ty), x ≥ y ↔ y.val ≤ x.val) ∧
    (∀ {ty} (x y : UScalar ty), x < y ↔ x.val < y.val) ∧ (∀ {ty} (x y : UScalar ty), x ≤ y ↔ x.val ≤ y.val) ∧
    (∀ {ty} (x y : UScalar ty), x = y ↔ x.val = y.val) ∧ (∀ {ty} (x y : UScalar ty), (x != y) = true ↔ ¬ x.val = y.val) ∧
    (∀ {ty} x h, (@UScalar.ofNatCore ty x h).val = x) ∧ (∀ {T : Type} (v : Slice T), v.len.val = v.val.length) ∧
    (∀ {T : Type} (v : Slice T), v.length = v.val.length) ∧ (∀ {T : Type} (v : alloc.vec.Vec T), v.length = v.val.length) ∧
    (∀ {T : Type} (v : alloc.vec.Vec T), (alloc.vec.Vec.len v).val = v.val.length) ∧
    (∀ {T : Type} (v : alloc.vec.Vec T), (alloc.vec.Vec.deref v).val = v.val) ∧
    (∀ {T : Type} {N} (v : Array T N), v.to_slice.val = v.val) ∧ (∀ x : U8, (UScalar.cast .Usize x).val = x.val) ∧
    (∀ x : U8, (UScalar.cast .U64 x).val = x.val) ∧ (∀ x : Usize, (UScalar.cast .U64 x).val = x.val) ∧
    (∀ x, (byte x).val = x.val) ∧ (∀ l, (bytes l).length = l.length) ∧
    (∀ {T : Type} (a b : List T), (a ++ b).length = a.length + b.length) ∧
    (∀ {T : Type} (a : T) (b : List T), (a :: b).length = b.length + 1) ∧ ∀ {T : Type}, ([] : List T).length = 0 :=
  ⟨fun _ _ => UScalar.lt_equiv .., fun _ _ => UScalar.le_equiv .., UScalar.lt_equiv, UScalar.le_equiv, UScalar.eq_equiv,
    fun _ _ => bne_iff_ne.trans (UScalar.eq_equiv ..).not, fun _ => UScalar.ofNatCore_val_eq, Slice.len_val, fun _ => rfl,
    fun _ => rfl, vec_len_val, deref_val, to_slice_val, U8.cast_Usize_val_eq, U8.cast_U64_val_eq, usize_cast_u64, byte_val, bytes_length,
    fun _ _ => List.length_append, fun _ _ => List.length_cons, List.length_nil⟩

/-! ## The operator ? on an Option -/
@[simp] theorem branch_some (x : T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x) = ok (.Continue x) := rfl
@[simp] theorem branch_none :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option T) = ok (.Break none) := rfl
@[simp] theorem from_residual_eq (x : Option core.convert.Infallible) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual T x = ok none := rfl

theorem try_none {β : Type} {f : core.ops.control_flow.ControlFlow (Option core.convert.Infallible) T → Result (Option β)}
    {post : Option β → Prop} (e : f (.Break none) = ok none) (h : (ok none : Result (Option β)) ⦃ post ⦄) :
    (core.option.Option.Insts.CoreOpsTry_traitTry.branch none >>= f) ⦃ post ⦄ := by rwa [branch_none, bind_tc_ok, e]
theorem try_some {β : Type} {f : core.ops.control_flow.ControlFlow (Option core.convert.Infallible) T → Result β} {post : β → Prop}
    {x : T} (h : f (.Continue x) ⦃ post ⦄) : (core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x) >>= f) ⦃ post ⦄ := by
  rwa [branch_some, bind_tc_ok]


/-! ## String literals -/
/-- The bytes of a short literal. The premise falls to decide. -/
theorem toStr_bytes (s : String) (h : (s.toList.flatMap String.utf8EncodeChar).length ≤ 2 ^ 32 - 1) :
    bytes (Rust.toStr s).val = (s.toList.flatMap String.utf8EncodeChar).map fun b => ⟨b.toNat, b.toNat_lt⟩ := by
  have := @usize_big
  simp only [Rust.toStr, Slice.from_val]
  rw [List.take_of_length_le (by rw [List.length_map]; omega), bytes, List.map_map]
  rfl
end Rust
open Rust

/-! ## The models -/
@[step] theorem core.hint.black_box_spec {T : Type} (x : T) : core.hint.black_box x ⦃ r => r = x ⦄ := by
  simp [core.hint.black_box]
@[step] theorem alloc.vec.Vec.is_empty_spec {T : Type} (A : Type) (v : alloc.vec.Vec T) :
    alloc.vec.Vec.is_empty A v ⦃ r => r = v.val.isEmpty ⦄ := by simp [alloc.vec.Vec.is_empty]
@[step] theorem alloc.vec.Vec.reserve_spec {T : Type} (A : Type) (v : alloc.vec.Vec T) (n : Usize)
    (h : v.val.length + n.val ≤ Usize.max) : alloc.vec.Vec.reserve A v n ⦃ r => r = v ⦄ := by
  rw [alloc.vec.Vec.reserve, if_pos h, WP.spec_ok]
@[step] theorem alloc.vec.Vec.pop_spec {T : Type} (A : Type) (v : alloc.vec.Vec T) :
    alloc.vec.Vec.pop A v ⦃ r => r.1 = v.val.getLast? ∧ r.2.val = v.val.dropLast ⦄ := by simp [alloc.vec.Vec.pop]
@[step] theorem core.num.U32.wrapping_neg_spec (x : U32) :
    core.num.U32.wrapping_neg x ⦃ r => r.val = (2 ^ 32 - x.val) % 2 ^ 32 ⦄ := by
  simp only [core.num.U32.wrapping_neg, spec_ok]; exact BitVec.toNat_neg x.bv
@[step] theorem core.num.U64.wrapping_neg_spec (x : U64) :
    core.num.U64.wrapping_neg x ⦃ r => r.val = (2 ^ 64 - x.val) % 2 ^ 64 ⦄ := by
  simp only [core.num.U64.wrapping_neg, spec_ok]; exact BitVec.toNat_neg x.bv
@[step] theorem zeroize.Zeroizing.new_spec {Z : Type} (i : zeroize.Zeroize Z) (x : Z) :
    zeroize.Zeroizing.new i x ⦃ r => r.val = x ⦄ := by simp [zeroize.Zeroizing.new]
@[step] theorem zeroize.Zeroizing.deref_spec {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x ⦃ r => r = x.val ⦄ := by
  simp [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
@[step] theorem core.num.U128.count_ones_spec (x : U128) :
    core.num.U128.count_ones x ⦃ r => r.val = ((List.range 128).filter x.val.testBit).length ⦄ := by
  have h : ((List.range 128).filter x.val.testBit).length ≤ 128 := (List.length_filter_le _ _).trans (by simp)
  simp only [core.num.U128.count_ones, spec_ok]
  exact u32_mk_val _ (by omega)
@[step] theorem core.num.U128.trailing_zeros_spec (x : U128) :
    core.num.U128.trailing_zeros x ⦃ r => r.val = (List.range 128).findIdx x.val.testBit ⦄ := by
  have h : (List.range 128).findIdx x.val.testBit ≤ 128 := List.findIdx_le_length.trans (by simp)
  simp only [core.num.U128.trailing_zeros, spec_ok]
  exact u32_mk_val _ (by omega)
@[step] theorem core.num.U64.trailing_zeros_spec (x : U64) :
    core.num.U64.trailing_zeros x ⦃ r => r.val = (List.range 64).findIdx x.val.testBit ⦄ := by
  have h : (List.range 64).findIdx x.val.testBit ≤ 64 := List.findIdx_le_length.trans (by simp)
  simp only [core.num.U64.trailing_zeros, spec_ok]
  exact u32_mk_val _ (by omega)
@[step] theorem core.num.U64.count_ones_spec (x : U64) :
    core.num.U64.count_ones x ⦃ r => r.val = ((List.range 64).filter x.val.testBit).length ⦄ := by
  have h : ((List.range 64).filter x.val.testBit).length ≤ 64 := (List.length_filter_le _ _).trans (by simp)
  simp only [core.num.U64.count_ones, spec_ok]
  exact u32_mk_val _ (by omega)
@[step] theorem core.num.Usize.ilog2_spec (x : Usize) (h : x.val ≠ 0) :
    core.num.Usize.ilog2 x ⦃ r => r.val = x.val.log2 ⦄ := by
  have hl : x.val.log2 < UScalarTy.Usize.numBits := (Nat.log2_lt h).2 (UScalar.hBounds x)
  have hw : UScalarTy.Usize.numBits ≤ 64 := by
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
  simp only [core.num.Usize.ilog2, h, if_false, spec_ok]
  exact u32_mk_val _ (by omega)
@[step] theorem core.num.Usize.wrapping_neg_spec (x : Usize) :
    core.num.Usize.wrapping_neg x ⦃ r => r.val = (2 ^ UScalarTy.Usize.numBits - x.val) % 2 ^ UScalarTy.Usize.numBits ⦄ := by
  simp only [core.num.Usize.wrapping_neg, spec_ok]
  exact BitVec.toNat_neg x.bv
@[step] theorem core.num.Usize.next_power_of_two_spec (x : Usize)
    (h : (if x.val ≤ 1 then 1 else 2 ^ ((x.val - 1).log2 + 1)) ≤ Usize.max) :
    core.num.Usize.next_power_of_two x ⦃ r => r.val = if x.val ≤ 1 then 1 else 2 ^ ((x.val - 1).log2 + 1) ⦄ := by
  simp only [core.num.Usize.next_power_of_two, h, if_true, spec_ok]
  exact usize_mk_val _ h
theorem Rust.roundUp_spec {ty : UScalarTy} (x y : UScalar ty) (hy : 0 < y.val) :
    Rust.roundUp x y ⦃ r => r.val = (x.val + y.val - 1) / y.val ⦄ := by
  rw [Rust.roundUp, if_neg (by omega)]
  have : (x.val + y.val - 1) / y.val ≤ x.val := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hy).2 (by
    have := Nat.le_mul_of_pos_right x.val hy; rw [Nat.succ_mul]; omega))
  exact (spec_ok _).2 (Nat.mod_eq_of_lt (this.trans_lt x.hBounds))
@[step] theorem core.num.Usize.div_ceil_spec (x y : Usize) (hy : 0 < y.val) :
    core.num.Usize.div_ceil x y ⦃ r => r.val = (x.val + y.val - 1) / y.val ⦄ := by
  exact Rust.roundUp_spec x y hy
@[step] theorem core.num.U32.div_ceil_spec (x y : U32) (hy : 0 < y.val) :
    core.num.U32.div_ceil x y ⦃ r => r.val = (x.val + y.val - 1) / y.val ⦄ := by
  exact Rust.roundUp_spec x y hy
@[step] theorem Pair.Insts.CoreDefaultDefault.default_spec {U T : Type} (u : core.default.Default U)
    (t : core.default.Default T) (a : U) (b : T) (ha : u.default = ok a) (hb : t.default = ok b) :
    Pair.Insts.CoreDefaultDefault.default u t ⦃ r => r = (a, b) ⦄ := by
  simp [Pair.Insts.CoreDefaultDefault.default, ha, hb]
@[step] theorem alloc.sync.Arc.Insts.CoreDefaultDefault.default_spec {T : Type} (t : core.default.Default T) (a : T)
    (ha : t.default = ok a) : alloc.sync.Arc.Insts.CoreDefaultDefault.default t ⦃ r => r = ⟨a⟩ ⦄ := by
  simp [alloc.sync.Arc.Insts.CoreDefaultDefault.default, ha]
@[step] theorem core.option.Option.Insts.CoreDefaultDefault.default_spec (T : Type) :
    core.option.Option.Insts.CoreDefaultDefault.default T ⦃ r => r = none ⦄ := by
  simp [core.option.Option.Insts.CoreDefaultDefault.default, spec_ok]
@[step] theorem alloc.vec.Vec.Insts.CoreDefaultDefault.default_spec (T : Type) :
    alloc.vec.Vec.Insts.CoreDefaultDefault.default T ⦃ r => r.val = [] ⦄ := by
  simp [alloc.vec.Vec.Insts.CoreDefaultDefault.default, spec_ok]
@[step] theorem core.mem.take_spec {T : Type} (inst : core.default.Default T) (x d : T) (h : inst.default = ok d) :
    core.mem.take inst x ⦃ r => r = (x, d) ⦄ := by
  simp [core.mem.take, h, spec_ok]
@[step] theorem Pair.Insts.CoreCmpPartialEqPair.eq_spec {U T : Type} (i : core.cmp.PartialEq U U)
    (j : core.cmp.PartialEq T T) (x y : U × T) (a b : Bool) (ha : i.eq x.1 y.1 = ok a) (hb : j.eq x.2 y.2 = ok b) :
    Pair.Insts.CoreCmpPartialEqPair.eq i j x y ⦃ r => r = (a && b) ⦄ := by
  cases a <;> simp [Pair.Insts.CoreCmpPartialEqPair.eq, ha, hb, spec_ok]
@[step] theorem Pair.Insts.CoreCmpPartialEqPair.ne_spec {U T : Type} (i : core.cmp.PartialEq U U)
    (j : core.cmp.PartialEq T T) (x y : U × T) (a b : Bool) (ha : i.ne x.1 y.1 = ok a) (hb : j.ne x.2 y.2 = ok b) :
    Pair.Insts.CoreCmpPartialEqPair.ne i j x y ⦃ r => r = (a || b) ⦄ := by
  cases a <;> simp [Pair.Insts.CoreCmpPartialEqPair.ne, ha, hb, spec_ok]
@[step] theorem Array.Insts.CoreCmpPartialOrdArray.partial_cmp_spec {T : Type} {N : Usize}
    (i : core.cmp.PartialOrd T T) (a b : Std.Array T N) (c : Option Ordering)
    (h : core.cmp.listCmp i.partial_cmp a.val b.val = ok c) :
    Array.Insts.CoreCmpPartialOrdArray.partial_cmp i a b ⦃ r => r = c ⦄ := by
  simp [Array.Insts.CoreCmpPartialOrdArray.partial_cmp, h, spec_ok]
@[step] theorem Array.Insts.CoreCmpPartialOrdArray.lt_spec {T : Type} {N : Usize}
    (i : core.cmp.PartialOrd T T) (a b : Std.Array T N) (c : Option Ordering)
    (h : core.cmp.listCmp i.partial_cmp a.val b.val = ok c) :
    Array.Insts.CoreCmpPartialOrdArray.lt i a b ⦃ r => r = decide (c = some .lt) ⦄ := by
  simp [Array.Insts.CoreCmpPartialOrdArray.lt, core.cmp.PartialOrd.lt_body,
    Array.Insts.CoreCmpPartialOrdArray.partial_cmp, h, spec_ok]
@[step] theorem Pair.Insts.CoreCmpPartialOrdPair.partial_cmp_spec {U T : Type} (i : core.cmp.PartialOrd U U)
    (j : core.cmp.PartialOrd T T) (x y : U × T) (a b : Option Ordering) (ha : i.partial_cmp x.1 y.1 = ok a)
    (hb : j.partial_cmp x.2 y.2 = ok b) :
    Pair.Insts.CoreCmpPartialOrdPair.partial_cmp i j x y ⦃ r => r = if a = some .eq then b else a ⦄ := by
  by_cases e : a = some .eq <;> simp [Pair.Insts.CoreCmpPartialOrdPair.partial_cmp, ha, hb, e, spec_ok]
@[step] theorem Pair.Insts.CoreCmpPartialOrdPair.lt_spec {U T : Type} (i : core.cmp.PartialOrd U U)
    (j : core.cmp.PartialOrd T T) (x y : U × T) (a b : Option Ordering) (ha : i.partial_cmp x.1 y.1 = ok a)
    (hb : j.partial_cmp x.2 y.2 = ok b) :
    Pair.Insts.CoreCmpPartialOrdPair.lt i j x y ⦃ r => r = decide ((if a = some .eq then b else a) = some .lt) ⦄ := by
  by_cases e : a = some .eq <;>
    simp [Pair.Insts.CoreCmpPartialOrdPair.lt, core.cmp.PartialOrd.lt_body,
      Pair.Insts.CoreCmpPartialOrdPair.partial_cmp, ha, hb, e, spec_ok]
@[step] theorem Pair.Insts.CoreCmpOrd.cmp_spec {U T : Type} (i : core.cmp.Ord U) (j : core.cmp.Ord T) (x y : U × T)
    (a b : Ordering) (ha : i.cmp x.1 y.1 = ok a) (hb : j.cmp x.2 y.2 = ok b) :
    Pair.Insts.CoreCmpOrd.cmp i j x y ⦃ r => r = if a = .eq then b else a ⦄ := by
  by_cases e : a = .eq <;> simp [Pair.Insts.CoreCmpOrd.cmp, ha, hb, e, spec_ok]
@[step] theorem alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default_spec (K V : Type) :
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default K V ⦃ r => r.items = [] ⦄ := by
  simp [alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default, spec_ok]
@[step] theorem core.mem.drop_spec {T : Type} (x : T) : core.mem.drop x ⦃ r => r = () ⦄ := by
  simp [core.mem.drop, spec_ok]
theorem core.cmp.listEq_lawful {T : Type} [DecidableEq T] (inst : core.cmp.PartialEq T T)
    (h : ∀ x y, inst.eq x y = ok (decide (x = y))) (a b : List T) :
    core.cmp.listEq inst a b = ok (decide (a = b)) := by
  induction a generalizing b with
  | nil => cases b <;> simp [core.cmp.listEq]
  | cons x a ih =>
    cases b with
    | nil => simp [core.cmp.listEq]
    | cons y b =>
      rw [core.cmp.listEq, h, bind_tc_ok]
      by_cases e : x = y
      · simp [e, ih]
      · simp [e]
@[step] theorem Array.Insts.CoreCmpPartialEqShared0Slice.eq_spec {T : Type} [DecidableEq T] {N : Usize}
    (inst : core.cmp.PartialEq T T) (h : ∀ x y, inst.eq x y = ok (decide (x = y))) (a : Std.Array T N)
    (s : Slice T) : Array.Insts.CoreCmpPartialEqShared0Slice.eq inst a s ⦃ r => r = decide (a.val = s.val) ⦄ := by
  unfold Array.Insts.CoreCmpPartialEqShared0Slice.eq
  split
  · rw [core.cmp.listEq_lawful inst h]; simp [spec_ok]
  · rename_i hl
    have : a.val ≠ s.val := fun e => hl (by rw [e])
    simp [this, spec_ok]
@[step] theorem core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec {T : Type} [DecidableEq T]
    (inst : core.cmp.PartialEq T T) (h : ∀ x y, inst.eq x y = ok (decide (x = y))) (a b : Option T) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq inst a b ⦃ r => r = decide (a = b) ⦄ := by
  cases a <;> cases b <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, h, spec_ok]
@[step] theorem core.result.Result.is_err_spec {T E : Type} (r : core.result.Result T E) :
    core.result.Result.is_err r ⦃ b => b = match r with | .Ok _ => false | .Err _ => true ⦄ := by
  cases r <;> simp [core.result.Result.is_err]
@[step] theorem I64.Insts.CoreConvertFromU32.from_spec (x : U32) :
    I64.Insts.CoreConvertFromU32.from x ⦃ r => r.val = x.val ⦄ := by
  simp [I64.Insts.CoreConvertFromU32.from, spec_ok]
@[step] theorem core.num.I64.pow_spec (x : I64) (e : U32) (h : -2 ^ 63 ≤ x.val ^ e.val ∧ x.val ^ e.val < 2 ^ 63) :
    core.num.I64.pow x e ⦃ r => r.val = x.val ^ e.val ⦄ := by
  unfold core.num.I64.pow
  rw [dif_pos h]
  simp
@[step] theorem alloc.vec.Vec.truncate_spec {T : Type} (A : Type) (v : alloc.vec.Vec T) (n : Usize) :
    alloc.vec.Vec.truncate A v n ⦃ r => r.val = v.val.take n.val ⦄ := by
  simp [alloc.vec.Vec.truncate]
@[step] theorem ct.open_spec {T : Type} (i : core.marker.Copy T) (x : T) : ct.open i x ⦃ r => r = x ⦄ := by simp [ct.open]
@[step] theorem ct.open_slice_spec {T : Type} (i : core.marker.Copy T) (x : Slice T) : ct.open_slice i x ⦃ _ => True ⦄ := by
  simp [ct.open_slice]
@[step] theorem ct.secret_spec {T : Type} (i : core.marker.Copy T) (x : T) : ct.secret i x ⦃ r => r = x ⦄ := by simp [ct.secret]
