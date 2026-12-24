import Refine.NunatakCores.Statement.Pool
import Rust.Std.Spec
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical

namespace Pool
variable {T : Type}
theorem index_eq (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [alloc.vec.Vec.index_slice_index, e]
theorem index_mut_eq (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val], v.set i) := by
  obtain ⟨⟨x, y⟩, e, rfl, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v i h)
  rw [alloc.vec.Vec.index_mut_slice_index, e]
theorem slice_index_eq (v : Slice T) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec v i h)
  exact e
theorem swap_eq (A : Type) (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    ∃ w, alloc.vec.Vec.swap_remove A v i = ok (v.val[i.val], w) ∧ w.val = out v.val i.val := by
  refine ⟨_, by rw [alloc.vec.Vec.swap_remove, dif_pos h], ?_⟩
  have : v.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp [out, List.getLast?_eq_some_getLast this]
theorem push_eq (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := spec_imp_exists (alloc.vec.Vec.push_spec v x h)
theorem out_map {α β : Type} (f : α → β) (l : List α) (i : ℕ) : (out l i).map f = out (l.map f) i := by
  unfold out
  rw [List.getLast?_map]
  cases l.getLast? <;> simp [List.map_dropLast, List.map_set]
theorem out_length {α : Type} (l : List α) (i : ℕ) : (out l i).length = l.length - 1 := by
  unfold out; cases l.getLast? <;> simp
theorem succ_eq (i : Usize) {n : ℕ} (h : i.val < n) (hn : n ≤ Usize.max) : ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j, e, hj⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨j, e, by simpa using hj⟩

theorem bytes_eq {N : Usize} {a b : Array U8 N} : bytes a.val = bytes b.val ↔ a = b :=
  ⟨fun h => Aeneas.Std.Array.ext _ _ (bytes_injective h), fun h => h ▸ rfl⟩
theorem nameId_inj {a b : items.Name} : nameId a = nameId b ↔ a = b := by
  obtain ⟨a, i⟩ := a; obtain ⟨b, j⟩ := b
  simp only [nameId, Prod.mk.injEq, bytes_eq, items.Name.mk.injEq, UScalar.eq_equiv]
theorem stand_inj {a b : pool.State} : stand a = stand b ↔ a = b := by
  cases a <;> cases b <;> simp only [stand, reduceCtorEq, Stand.bound.injEq, Prod.mk.injEq, bytes_eq, pool.State.Bound.injEq, UScalar.eq_equiv]
theorem name_eq (a b : items.Name) : items.Name.Insts.CoreCmpPartialEqName.eq a b = ok (decide (nameId a = nameId b)) := by
  obtain ⟨a, i⟩ := a; obtain ⟨b, j⟩ := b
  simp only [items.Name.Insts.CoreCmpPartialEqName.eq, array_eq, bind_tc_ok, nameId_inj, items.Name.mk.injEq]
  by_cases h : a = b <;> simp [h]
theorem state_eq (a b : pool.State) : pool.State.Insts.CoreCmpPartialEqState.eq a b = ok (decide (stand a = stand b)) := by
  rw [show decide (stand a = stand b) = decide (a = b) from decide_eq_decide.2 stand_inj]
  cases a <;> cases b <;> simp [pool.State.Insts.CoreCmpPartialEqState.eq, read_discriminant, pool.State.read_discriminant, array_eq]
  rename_i a i b j
  by_cases h : a = b <;> simp [h, lift]
theorem state_ne (a b : pool.State) : core.cmp.PartialEq.ne.trait_default pool.State.Insts.CoreCmpPartialEqState a b =
    ok (!decide (stand a = stand b)) := ne_of_eq _ (state_eq a b)
theorem holds_eq (L : view.Limits) (r : U64) : view.Limits.holds L r = ok true := rfl
theorem sets_ok : ∃ r, rule.SETS = ok r := by unfold rule.SETS; exact (spec_imp_exists (U64.ShiftLeft_IScalar_spec _ _ (by simp) (by simp))).imp fun _ h => h.1
theorem part_ok : ∃ r, rule.PART = ok r := by unfold rule.PART; exact (spec_imp_exists (U64.ShiftLeft_IScalar_spec _ _ (by simp) (by simp))).imp fun _ h => h.1
theorem lock_ok : ∃ r, rule.LOCK = ok r := by unfold rule.LOCK; exact (spec_imp_exists (U64.ShiftLeft_IScalar_spec _ _ (by simp) (by simp))).imp fun _ h => h.1
theorem drop_ok : ∃ r, rule.DROP_AT_FAIL = ok r := by
  unfold rule.DROP_AT_FAIL; exact (spec_imp_exists (U64.ShiftLeft_IScalar_spec _ _ (by simp) (by simp))).imp fun _ h => h.1
theorem void_ok : ∃ r, rule.VOID = ok r := by unfold rule.VOID; exact (spec_imp_exists (U64.ShiftLeft_IScalar_spec _ _ (by simp) (by simp))).imp fun _ h => h.1
end Pool

@[step] theorem name_eq_spec (a b : items.Name) : items.Name.Insts.CoreCmpPartialEqName.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  simp [Pool.name_eq, Pool.nameId_inj]
@[step] theorem state_eq_spec (a b : pool.State) : pool.State.Insts.CoreCmpPartialEqState.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  simp [Pool.state_eq, Pool.stand_inj]
@[step] theorem state_ne_spec (a b : pool.State) :
    core.cmp.PartialEq.ne.trait_default pool.State.Insts.CoreCmpPartialEqState a b ⦃ r => (r = true ↔ a ≠ b) ⦄ := by
  simp [Pool.state_ne, Pool.stand_inj]
@[step] theorem allows_spec (a : pool.Open) (message : Array U8 64#usize) :
    pool.Open.allows a message ⦃ r => (r = true ↔ a.approvers.val = 0 ∨ a.approved = some message) ⦄ := by
  unfold pool.Open.allows
  split
  · rename_i h; simp [h]
  · rename_i h
    refine spec_mono (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ (fun x y => by convert array_eq x y) _ _) ?_
    rintro _ rfl
    have : a.approvers.val ≠ 0 := fun e => h (by scalar_tac)
    simp [this]

end Refine.NunatakCores
