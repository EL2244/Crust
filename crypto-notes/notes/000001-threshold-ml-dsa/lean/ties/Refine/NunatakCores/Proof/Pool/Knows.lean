import Refine.NunatakCores.Proof.Pool.Base
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical

namespace Pool
theorem exists_take {α : Type} (l : List α) (q : α → Prop) {i : ℕ} (h : i < l.length) :
    (∃ x ∈ l.take (i + 1), q x) ↔ (∃ x ∈ l.take i, q x) ∨ q l[i] := by
  rw [List.take_succ_eq_append_getElem h]
  simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]

theorem names_batch_spec (a : pool.Open) (g : Array U8 64#usize) :
    pool.Open.names_batch a g ⦃ r => (r = true ↔ a.batch = g ∨ ∃ x ∈ a.names.val, x.batch = g) ⦄ := by
  unfold pool.Open.names_batch pool.Open.names_batch_loop
  rw [array_eq, bind_tc_ok]
  refine index_loop _ (fun i (r : Bool) => (r = true ↔ a.batch = g ∨ ∃ x ∈ a.names.val.take i, x.batch = g)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < a.names.val.length := by simpa using hi
    simp only [pool.Open.names_batch_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi, array_eq]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [exists_take _ _ hi, ← or_assoc, ← h, Bool.or_eq_true, decide_eq_true_eq]
  · intro it it' r e h
    simp only [pool.Open.names_batch_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem knows_items (v : alloc.vec.Vec pool.Held) (g : Array U8 64#usize) :
    pool.Pool.knows_loop0 ⟨0#usize, alloc.vec.Vec.len v⟩ v g false ⦃ r => (r = true ↔ ∃ x ∈ v.val, x.«name».batch = g) ⦄ := by
  unfold pool.Pool.knows_loop0
  refine index_loop _ (fun i (r : Bool) => (r = true ↔ ∃ x ∈ v.val.take i, x.«name».batch = g)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < v.val.length := by simpa using hi
    simp only [pool.Pool.knows_loop0.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi, array_eq]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [exists_take _ _ hi, ← h, Bool.or_eq_true, decide_eq_true_eq]
  · intro it it' r e h
    simp only [pool.Pool.knows_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem knows_attempts (v : alloc.vec.Vec pool.Open) (g : Array U8 64#usize) (out : Bool) :
    pool.Pool.knows_loop1 ⟨0#usize, alloc.vec.Vec.len v⟩ v g out ⦃ r =>
      (r = true ↔ out = true ∨ ∃ a ∈ v.val, a.batch = g ∨ ∃ x ∈ a.names.val, x.batch = g) ⦄ := by
  unfold pool.Pool.knows_loop1
  refine index_loop _ (fun i (r : Bool) => (r = true ↔ out = true ∨ ∃ a ∈ v.val.take i, a.batch = g ∨ ∃ x ∈ a.names.val, x.batch = g))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < v.val.length := by simpa using hi
    simp only [pool.Pool.knows_loop1.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
    refine spec_bind (names_batch_spec _ g) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [exists_take _ _ hi, ← or_assoc, ← h, Bool.or_eq_true, hb]
  · intro it it' r e h
    simp only [pool.Pool.knows_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
end Pool

theorem knowing_holds : Knowing := fun _ ρ p g => by
  unfold pool.Pool.knows
  refine spec_bind (Pool.knows_items p.items g) fun b hb => spec_mono (Pool.knows_attempts p.attempts g b) fun r hr => ?_
  rw [hr, hb]
  simp only [Memory.Knows, Memory.names, Memory.keys, memory, List.mem_append, List.mem_map, List.mem_flatMap, or_and_right, exists_or,
    and_or_left, or_assoc]
  refine or_congr ⟨?_, ?_⟩ (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, e⟩; exact ⟨x, hx, Pool.bytes_eq.1 e⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, e⟩; exact ⟨a, ha, Pool.bytes_eq.1 e⟩
  · rintro ⟨a, ha, x, hx, rfl⟩; exact ⟨_, ⟨_, ⟨a, ha, rfl⟩, List.mem_map_of_mem hx⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, hx⟩, e⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨a, ha, y, hy, Pool.bytes_eq.1 e⟩

end Refine.NunatakCores
