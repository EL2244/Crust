import Rust.Std.Spec
import Refine.LargeEngine.Proof.Matrices.Gauss
/-! # Reads and writes of cells as equations -/
namespace Refine.LargeEngine.Proof.Gauss
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
variable {T : Type} [Inhabited T]

theorem mul_eq {a b : Usize} (h : a.val * b.val < 2 ^ 32) : ∃ c : Usize, a * b = ok c ∧ c.val = a.val * b.val :=
  spec_imp_exists (Usize.mul_spec (by have := @usize_big; omega))
theorem add_eq {a b : Usize} (h : a.val + b.val < 2 ^ 32) : ∃ c : Usize, a + b = ok c ∧ c.val = a.val + b.val :=
  spec_imp_exists (Usize.add_spec (by have := @usize_big; omega))
theorem square_lt {n : ℕ} (h : n < 2 ^ 16) : n * n < 2 ^ 32 := by nlinarith
/-- The place of entry (i, j) in a square matrix. -/
theorem place {n i j : Usize} (hn : n.val < 2 ^ 16) (hi : i.val < n.val) (hj : j.val < n.val) :
    ∃ a p : Usize, i * n = ok a ∧ a + j = ok p ∧ p.val = i.val * n.val + j.val ∧ p.val < n.val * n.val := by
  have h := place_lt hi hj
  have := square_lt hn
  obtain ⟨a, e, ha⟩ := mul_eq (a := i) (b := n) (by omega)
  obtain ⟨p, e', hp⟩ := add_eq (a := a) (b := j) (by omega)
  exact ⟨a, p, e, e', by omega, by omega⟩
theorem sget (s : Slice T) (p : Usize) (h : p.val < s.val.length) : s.index_usize p = ok s.val[p.val]! := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s p h)
  rw [e, getElem!_pos]
omit [Inhabited T] in
theorem sput (s : Slice T) (p : Usize) (v : T) (h : p.val < s.val.length) : s.update p v = ok (s.set p v) := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.update_spec s p v h)
  exact e
theorem vget (v : alloc.vec.Vec T) (p : Usize) (h : p.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v p = ok v.val[p.val]! := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v p h)
  rw [alloc.vec.Vec.index_slice_index, e, getElem!_pos]
theorem vput (v : alloc.vec.Vec T) (p : Usize) (h : p.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v p = ok (v.val[p.val]!, v.set p) := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, ← alloc.vec.Vec.index_slice_index, vget v p h, bind_tc_ok]
theorem aget {n : Usize} (v : Array T n) (i : Usize) (h : i.val < n.val) : v.index_usize i = ok v.val[i.val]! := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Array.index_usize_spec v i (by simpa using h))
  rw [e, getElem!_pos]
omit [Inhabited T] in
theorem aput {n : Usize} (v : Array T n) (i : Usize) (x : T) (h : i.val < n.val) : v.update i x = ok (v.set i x) := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (Array.update_spec v i x (by simpa using h))
  exact e
omit [Inhabited T] in
theorem clone_vec (c : core.clone.Clone T) (h : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) : alloc.vec.CloneVec.clone c v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := v.slice) fun _ _ => h _)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem bang_set {l : List T} {p q : ℕ} (v : T) (h : p < l.length) : (l.set p v)[q]! = if q = p then v else l[q]! := by
  split_ifs with e
  · subst e; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem bang_replicate {k q : ℕ} (v : T) (h : q < k) : (List.replicate k v)[q]! = v := by
  rw [getElem!_pos _ _ (by simpa using h), List.getElem_replicate]
variable {R : Type} {V : T → R → Prop} {n : ℕ} {l : List T} {A : ℕ → ℕ → R}
theorem Sq.at (h : Sq V n l A) {i j p : ℕ} (hi : i < n) (hj : j < n) (hp : p = i * n + j) : V l[p]! (A i j) := hp ▸ h.2 i hi j hj
theorem Sq.replicate {z : T} {y : R} (h : V z y) (e : l = List.replicate (n * n) z) : Sq V n l fun _ _ => y :=
  ⟨by simp [e], fun _ hi _ hj => by rw [e, bang_replicate _ (place_lt hi hj)]; exact h⟩
theorem Sq.mem (h : Sq V n l A) {a : T} (ha : a ∈ l) : ∃ y, V a y := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ha
  have hn : 0 < n := Nat.pos_of_ne_zero fun e => by have := h.1; subst e; omega
  have := h.at (i := p / n) (j := p % n) (p := p) (Nat.div_lt_of_lt_mul (h.1 ▸ hp)) (Nat.mod_lt _ hn) (Nat.div_add_mod' p n).symm
  exact ⟨_, getElem!_pos l p hp ▸ this⟩

end Refine.LargeEngine.Proof.Gauss
