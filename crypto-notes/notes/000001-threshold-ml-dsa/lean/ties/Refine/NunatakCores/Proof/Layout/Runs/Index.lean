import Refine.NunatakCores.Proof.Layout.Runs.Shape
/-! # Reads by index as equations -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
variable {α : Type}

theorem vec_at {v : alloc.vec.Vec α} {i : Usize} {x} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x ∧ v.index_usize i = ok x := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ y => y = v.val[i.val] ⦄ := by step*
  obtain ⟨y, e, rfl⟩ := spec_imp_exists this
  exact ⟨e, by simpa using e⟩
theorem slice_at {v : Slice α} {i : Usize} {x} (h : v.val[i.val]? = some x) : Slice.index_usize v i = ok x := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have : Slice.index_usize v i ⦃ y => y = v.val[i.val] ⦄ := by step*
  obtain ⟨y, e, rfl⟩ := spec_imp_exists this
  exact e
theorem array_at {n : Usize} {v : Array α n} {i : Usize} {x} (h : v.val[i.val]? = some x) : Array.index_usize v i = ok x := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have : Array.index_usize v i ⦃ y => y = v.val[i.val] ⦄ := by step*
  obtain ⟨y, e, rfl⟩ := spec_imp_exists this
  exact e
theorem two_at {v : Array α 2#usize} {a b} (h : v.val = [a, b]) : Array.index_usize v 0#usize = ok a ∧ Array.index_usize v 1#usize = ok b :=
  ⟨array_at (by simp [h]), array_at (by simp [h])⟩
theorem nats_at {ty} {v : List (UScalar ty)} {l : List ℕ} (h : nats v = l) {i : ℕ} (hl : i < l.length) : ∃ x, v[i]? = some x ∧ x.val = l[i] := by
  subst h
  have : i < v.length := by simpa [nats] using hl
  exact ⟨v[i], List.getElem?_eq_getElem this, by simp [nats]⟩
theorem nats_two {v : Array Usize 2#usize} {a b : ℕ} (h : nats v.val = [a, b]) : ∃ x y, v.val = [x, y] ∧ x.val = a ∧ y.val = b := by
  match hv : v.val, h with
  | [x, y], h => simpa [nats] using h
theorem shl_one {i : Usize} (h : i.val < 32) : (1#u32 <<< i : Result U32) = ok (word32 (2 ^ i.val)) := by
  have : (1#u32 <<< i : Result U32) ⦃ y => y = word32 (2 ^ i.val) ⦄ := by
    step as ⟨y, hy⟩
    have : 2 ^ i.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) h
    refine set_eq ?_
    rw [hy, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  obtain ⟨y, e, rfl⟩ := spec_imp_exists this
  exact e

end Refine.NunatakCores.Proof.Lay
