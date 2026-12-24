import Refine.Nunatak.Statement.Check
import Refine.Nunatak.Proof.Wipe
import Refine.Mldsa.Proof.Keccak
import Nunatak.Engine.Proof.Check.Levels
/-! # Lists of field values, and the laws as steps -/
noncomputable section
namespace Refine.Nunatak.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Refine.Mldsa Finset
open _root_.Nunatak.Engine.Check (rel width blocks count offset vecAt IsNode lag ext takeAt block least before)

variable {F B : Type} {fi : nunatak.field.Field F B} {R : Reading F B}

theorem rd_get {l : List F} {i : ℕ} (h : i < l.length) : rd R l i = R.val l[i] := by simp [rd, h]
theorem rd_past {l : List F} {i : ℕ} (h : l.length ≤ i) : rd R l i = 0 := by simp [rd, h]
theorem tab_get {l : List B} {i : ℕ} (h : i < l.length) : tab R l i = R.small l[i] := by simp [tab, h]
theorem tab_past {l : List B} {i : ℕ} (h : l.length ≤ i) : tab R l i = 0 := by simp [tab, h]
theorem rd_append (l m : List F) (i : ℕ) : rd R (l ++ m) i = if i < l.length then rd R l i else rd R m (i - l.length) := by
  unfold rd; rw [List.getElem?_append]; split <;> rfl
theorem rd_concat (l : List F) (x : F) (i : ℕ) : rd R (l ++ [x]) i = if i = l.length then R.val x else rd R l i := by
  rw [rd_append]
  split_ifs with a b b
  · omega
  · rfl
  · simp [rd, b]
  · rw [rd_past (by simp; omega), rd_past (by omega)]
theorem rd_cons (l : List F) (x : F) (i : ℕ) : rd R (x :: l) i = ext (R.val x) (rd R l) i := by
  cases i <;> simp [rd, Nunatak.Engine.Check.ext]
theorem rd_set {l : List F} {j : ℕ} (h : j < l.length) (x : F) (i : ℕ) :
    rd R (l.set j x) i = if i = j then R.val x else rd R l i := by
  unfold rd; rw [List.getElem?_set]
  by_cases e : i = j
  · subst e; simp [h]
  · simp [e, Ne.symm e]
theorem tab_concat (l : List B) (x : B) (i : ℕ) : tab R (l ++ [x]) i = if i = l.length then R.small x else tab R l i := by
  unfold tab; rw [List.getElem?_append]
  split_ifs with a b b
  · omega
  · rfl
  · simp [b]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem tab_set {l : List B} {j : ℕ} (h : j < l.length) (x : B) (i : ℕ) :
    tab R (l.set j x) i = if i = j then R.small x else tab R l i := by
  unfold tab; rw [List.getElem?_set]
  by_cases e : i = j
  · subst e; simp [h]
  · simp [e, Ne.symm e]
@[simp] theorem Wf.nil : Wf R [] := fun _ h => by cases h
@[simp] theorem SWf.nil : SWf R [] := fun _ h => by cases h
theorem Wf.append {l m : List F} (a : Wf R l) (b : Wf R m) : Wf R (l ++ m) := fun x h => (List.mem_append.1 h).elim (a x) (b x)
theorem Wf.concat {l : List F} {x : F} (a : Wf R l) (b : R.wf x) : Wf R (l ++ [x]) :=
  a.append fun y h => by rw [List.mem_singleton.1 h]; exact b
theorem Wf.cons {l : List F} {x : F} (b : R.wf x) (a : Wf R l) : Wf R (x :: l) :=
  fun y h => (List.mem_cons.1 h).elim (fun e => e ▸ b) (a y)
theorem Wf.set {l : List F} {x : F} (a : Wf R l) (b : R.wf x) (j : ℕ) : Wf R (l.set j x) :=
  fun y h => (List.mem_or_eq_of_mem_set h).elim (a y) fun e => e ▸ b
theorem SWf.concat {l : List B} {x : B} (a : SWf R l) (b : R.swf x) : SWf R (l ++ [x]) :=
  fun y h => (List.mem_append.1 h).elim (a y) fun e => by rw [List.mem_singleton.1 e]; exact b
theorem SWf.set {l : List B} {x : B} (a : SWf R l) (b : R.swf x) (j : ℕ) : SWf R (l.set j x) :=
  fun y h => (List.mem_or_eq_of_mem_set h).elim (a y) fun e => e ▸ b
/-- One more value at the end. -/
theorem Held.concat {l : List F} {n U} {x : F} (h : Held R l n U) (a : R.wf x) (b : R.val x = U n) :
    Held R (l ++ [x]) (n + 1) U := ⟨by simp [h.1], h.2.1.concat a, fun i hi => by
  rw [rd_concat, h.1]; split
  · rename_i e; rw [b, e]
  · exact h.2.2 i (by omega)⟩
theorem Held.nil (U : ℕ → R.E) : Held R [] 0 U := ⟨rfl, .nil, fun _ h => by omega⟩
theorem Held.congr {l : List F} {n U U'} (h : Held R l n U) (e : ∀ i < n, U i = U' i) : Held R l n U' :=
  ⟨h.1, h.2.1, fun i hi => (h.2.2 i hi).trans (e i hi)⟩
theorem Held.self {l : List F} (h : Wf R l) : Held R l l.length (rd R l) := ⟨rfl, h, fun _ _ => rfl⟩

/-! ## Reading and writing places -/

theorem slice_at (s : Slice F) (i : Usize) (h : i.val < s.val.length) (w : Wf R s.val) :
    Slice.index_usize s i ⦃ x => R.wf x ∧ R.val x = rd R s.val i.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, rd_get h]; exact ⟨w _ (List.getElem_mem _), rfl⟩
theorem vec_at (s : alloc.vec.Vec F) (i : Usize) (h : i.val < s.val.length) (w : Wf R s.val) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) s i ⦃ x => R.wf x ∧ R.val x = rd R s.val i.val ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  step as ⟨x, hx⟩
  rw [hx, rd_get h]; exact ⟨w _ (List.getElem_mem _), rfl⟩
/-- The form in which step meets the index of a vector. -/
theorem vec_get (s : alloc.vec.Vec F) (i : Usize) (h : i.val < s.val.length) (w : Wf R s.val) :
    alloc.vec.Vec.index_usize s i ⦃ x => R.wf x ∧ R.val x = rd R s.val i.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, rd_get h]; exact ⟨w _ (List.getElem_mem _), rfl⟩
theorem table_at (s : Slice B) (i : Usize) (h : i.val < s.val.length) (w : SWf R s.val) :
    Slice.index_usize s i ⦃ x => R.swf x ∧ R.small x = tab R s.val i.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, tab_get h]; exact ⟨w _ (List.getElem_mem _), rfl⟩
variable (L : Laws fi R)
include L
theorem Laws.clears : Clears (nunatak.zeroize.Zeroize.Blanket fi.zeroizeDefaultIsZeroesInst) := ⟨fun _ => L.wipe.1⟩
theorem Laws.sclears : Clears fi.ScalarInst.zeroizeZeroizeInst := ⟨L.wipe.2⟩
theorem wipe_spec (v : alloc.vec.Vec F) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (nunatak.zeroize.Zeroize.Blanket fi.zeroizeDefaultIsZeroesInst) v ⦃ _ => True ⦄ := vec_zeroize_spec (h := L.clears) _ v
theorem swipe_spec (v : alloc.vec.Vec B) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize fi.ScalarInst.zeroizeZeroizeInst v ⦃ _ => True ⦄ :=
  vec_zeroize_spec (h := L.sclears) _ v
theorem extend_values (v : alloc.vec.Vec F) (s : Slice F) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice fi.coremarkerCopyInst.cloneInst v s ⦃ r => r.val = v.val ++ s.val ⦄ :=
  extend_spec' _ L.copy.1 v s h
theorem bytes_spec : fi.BYTES ⦃ n => n.val = R.size ⦄ := by
  obtain ⟨n, a, b⟩ := L.size.1; rw [a]; exact .ret b
theorem zeros_spec (n : Usize) : nunatak.proof.zeros fi n ⦃ r => Held R r.val n.val fun _ => 0 ⦄ := by
  have zero := L.zero
  unfold nunatak.proof.zeros nunatak.proof.zeros_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec F) => Held R o.val k fun _ => 0) _ _ _ _ (by simp) (.nil _) ?_ ?_
  · intro i it it' o hi e h
    simp only [nunatak.proof.zeros_loop.body, e, bind_tc_ok]
    step with zero as ⟨t, a, b⟩
    have := h.1
    step as ⟨o', ho⟩
    exact ⟨_, rfl, ho ▸ h.concat a b⟩
  · intro it it' o e h
    simp only [nunatak.proof.zeros_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

end Refine.Nunatak.Check
