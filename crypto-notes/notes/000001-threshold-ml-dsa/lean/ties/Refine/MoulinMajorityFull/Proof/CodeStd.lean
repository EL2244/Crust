import Refine.MoulinMajorityFull.Proof.Stream
open Rust
namespace Refine.MoulinMajorityFull.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
open Common (Bytes)
variable {T : Type}

theorem usize_big : 2 ^ 32 - 1 ≤ Usize.max := by have := Usize.bounds_eq; scalar_tac
theorem usize_small : Usize.max < 2 ^ 64 := by have := Usize.bounds_eq; scalar_tac
@[scoped simp] theorem vec_mk_val (s : Slice T) : (⟨s⟩ : alloc.vec.Vec T).val = s.val := rfl
@[scoped simp] theorem deref_val (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
@[scoped simp] theorem with_capacity_val (n : Usize) : (alloc.vec.Vec.with_capacity T n).val = [] := rfl
@[scoped simp] theorem to_slice_val {N : Usize} (a : Array T N) : a.to_slice.val = a.val := by simp

theorem vec_len_val (v : alloc.vec.Vec T) : (alloc.vec.Vec.len v).val = v.val.length := by simp
theorem usize_cast_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by have := usize_small; scalar_tac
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

@[scoped step] theorem extend_spec (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) fun _ _ => rfl)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i h'; rw [Result.match.isOk, e, Result.ok.injEq] at h'; subst h'; simp
  all_goals simp_all
@[scoped step] theorem to_vec_spec (s : Slice U8) : alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s fun _ _ => rfl)
  simp [e]
theorem vec_clone (v : alloc.vec.Vec U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem array_clone {N : Usize} (a : Array U8 N) : core.array.CloneArray.clone core.clone.CloneU8 a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 a fun _ _ => rfl)
  exact e
@[scoped step] theorem secret_extend_spec (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes v s ⦃ r => alloc.vec.Vec.val r = v.val ++ s.val ⦄ := by
  unfold secret.SecretVec.extend_from_slice secret.SecretVec.room
  simp only [bind_tc_ok]
  step as ⟨r, e⟩
  exact e

theorem slice_eq (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (bytes a.val = bytes b.val)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
    fun x y => by simp)
  rw [e, Bool.eq_iff_iff.2 (h.trans ((Slice.eq_iff a b).trans (bytes_inj.symm.trans decide_eq_true_iff.symm)))]
theorem array_eq {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (fixed N a.val = fixed N b.val)) := by
  have := slice_eq a.to_slice b.to_slice
  simp only [to_slice_val, bytes_inj, ← fixed_inj a.property b.property] at this
  rw [← this]
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
theorem slice_ne (a b : Slice U8) : core.cmp.PartialEq.ne.trait_default
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = ok (decide (bytes a.val ≠ bytes b.val)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, slice_eq]
theorem shared_ne (a b : Slice U8) : core.cmp.impls.PartialEqShared.ne
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = ok (decide (bytes a.val ≠ bytes b.val)) := by
  simp [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default, slice_eq]

@[scoped simp] theorem branch_some (x : T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x) = ok (.Continue x) := rfl
@[scoped simp] theorem branch_none :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option T) = ok (.Break none) := rfl
@[scoped simp] theorem from_residual_eq (x : Option core.convert.Infallible) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual T x = ok none := rfl

theorem attempt_none {β : Type} {f : core.ops.control_flow.ControlFlow (Option core.convert.Infallible) T → Result (Option β)}
    {post : Option β → Prop} (e : f (.Break none) = ok none) (h : (ok none : Result (Option β)) ⦃ post ⦄) :
    (core.option.Option.Insts.CoreOpsTry_traitTry.branch none >>= f) ⦃ post ⦄ := by rwa [branch_none, bind_tc_ok, e]
theorem attempt_some {β : Type} {f : core.ops.control_flow.ControlFlow (Option core.convert.Infallible) T → Result β} {post : β → Prop}
    {x : T} (h : f (.Continue x) ⦃ post ⦄) : (core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x) >>= f) ⦃ post ⦄ := by
  rwa [branch_some, bind_tc_ok]

theorem vb_between (l : List U8) (a b : ℕ) : bytes (l.slice a b) = between (bytes l) a b := by simp [List.slice, between, bytes_take, bytes_drop]
theorem vb_getD {l : List U8} {i : ℕ} (h : i < l.length) : ((bytes l).getD i 0).val = l[i].val := by
  simp [bytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
theorem toLE_vb (n : ℕ) (x : BitVec (8 * n)) : bytes (x.toLEBytes.map (@UScalar.mk .U8)) = MoulinMajority.le n x.toNat := toLE n x
end Refine.MoulinMajorityFull.Code
