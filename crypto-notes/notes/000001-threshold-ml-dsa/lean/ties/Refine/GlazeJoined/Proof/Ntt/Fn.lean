import Refine.GlazeJoined.Proof.Defs
import Refine.GlazeProof.Proof.Poly
/-! # Vectors and matrices of words as functions of their places -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow

/-- The n words of l hold the values of g. -/
def Fn (l : List Fp) (n : ℕ) (g : ℕ → F) : Prop := Holds l ((List.range n).map g)
/-- Wiping a vector of elements returns. -/
theorem wipe_fps (v : alloc.vec.Vec glaze_proof.field.Fp) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) v = .ok (alloc.vec.Vec.new _) := by
  obtain ⟨d, hd⟩ : ∃ d, glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes.coredefaultDefaultInst.default = .ok d := ⟨_, rfl⟩
  have each (l : List glaze_proof.field.Fp) : ∃ m, zeroize.each (zeroize.Zeroize.Blanket glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes).zeroize l = .ok m := by
    induction l with
    | nil => exact ⟨_, rfl⟩
    | cons x l ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨⟨d :: m.val, by simp [m.property]⟩, by
        rw [zeroize.each, hm, show (zeroize.Zeroize.Blanket glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes).zeroize x = .ok d from hd]; simp only [bind_tc_ok]⟩
  obtain ⟨m, hm⟩ := each v.val
  simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm, bind_tc_ok]

namespace Fn
variable {l : List Fp} {n : ℕ} {g g' : ℕ → F}
theorem length (h : Fn l n g) : l.length = n := by simpa using Holds.length h
theorem get (h : Fn l n g) {i : ℕ} (hi : i < l.length) : Canon l[i] ∧ fp l[i] = g i :=
  ⟨Holds.canon h hi, by rw [Holds.get h hi, getD_map_range _ (h.length ▸ hi)]⟩
theorem congr (h : Fn l n g) (e : ∀ i < n, g i = g' i) : Fn l n g' := by
  unfold Fn at *; rwa [← List.map_congr_left fun i hi => e i (List.mem_range.1 hi)]
theorem of (hl : l.length = n) (h : ∀ i (hi : i < l.length), Canon l[i] ∧ fp l[i] = g i) : Fn l n g :=
  ⟨fun w hw => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw; exact (h i hi).1,
    List.ext_getElem (by simpa using hl) fun i h1 _ => by simpa using (h i (by simpa using h1)).2⟩
theorem set (h : Fn l n g) (i : ℕ) {w : Fp} {a : F} (c : Canon w) (e : fp w = a) : Fn (l.set i w) n (Function.update g i a) :=
  of (by simpa using h.length) fun j hj => by
    have hj' : j < l.length := by simpa using hj
    rw [List.getElem_set]
    split
    · rename_i q; subst q; simpa using ⟨c, e⟩
    · rename_i q; rw [Function.update_of_ne (Ne.symm q)]; exact h.get hj'
theorem zero (n : ℕ) : Fn (List.replicate n Fp.ZERO) n 0 :=
  of (by simp) fun i _ => by simpa using ⟨Glaze.zero_canon, Glaze.zero_fp⟩
theorem nil : Fn [] 0 g := Holds.nil
theorem push (h : Fn l n g) {w : Fp} (c : Canon w) (e : fp w = g n) : Fn (l ++ [w]) (n + 1) g := by
  unfold Fn; rw [List.range_succ, List.map_append]; exact Holds.push h c e
theorem append {m : ℕ} {l' : List Fp} (h : Fn l n g) (h' : Fn l' m fun i => g (n + i)) : Fn (l ++ l') (n + m) g := by
  unfold Fn; rw [List.range_add, List.map_append, List.map_map]; exact Holds.append h h'
theorem slice (h : Fn l n g) (a b : ℕ) (hb : a + b ≤ n) : Fn ((l.drop a).take b) b fun i => g (a + i) :=
  of (by have := h.length; simp; omega) fun i hi => by
    have := h.length
    have hi' : i < b := by simp at hi; omega
    simpa using h.get (i := a + i) (by omega)
theorem words (h : Fn l n g) : ∀ w ∈ l, Canon w := h.1
end Fn
theorem range_getD (x : List F) : (List.range x.length).map (x.getD · 0) = x := (map_range_getD x id).trans (List.map_id x)
theorem Fn.holds {l : List Fp} {x : List F} (h : Holds l x) : Fn l x.length (x.getD · 0) := by
  unfold Fn; rwa [range_getD]
theorem Fn.holds' {l : List Fp} {x : List F} {n : ℕ} (h : Holds l x) (e : x.length = n) : Fn l n (x.getD · 0) := e ▸ Fn.holds h
theorem Fn.to {l : List Fp} {x : List F} (h : Fn l x.length (x.getD · 0)) : Holds l x := by
  unfold Fn at h; rwa [range_getD] at h
theorem getD_range' (g : ℕ → F) (n i : ℕ) : ((List.range n).map g).getD i 0 = if i < n then g i else 0 := by
  split
  · exact getD_map_range g ‹_›
  · exact List.getD_eq_default _ _ (by simp; omega)
theorem eval_range (g : ℕ → F) (n : ℕ) (x : F) : eval ((List.range n).map g) x = ∑ i ∈ range n, g i * x ^ i := by
  rw [eval, List.length_map, List.length_range]
  exact sum_congr rfl fun i hi => by rw [getD_map_range _ (mem_range.1 hi)]

/-- The m rows of v have n words each and hold the values of g. -/
def Grid (v : List Fps) (m n : ℕ) (g : ℕ → ℕ → F) : Prop := v.length = m ∧ ∀ i (hi : i < v.length), Fn v[i].val n (g i)
namespace Grid
variable {v : List Fps} {m n : ℕ} {g g' : ℕ → ℕ → F}
theorem congr (h : Grid v m n g) (e : ∀ i < m, ∀ j < n, g i j = g' i j) : Grid v m n g' :=
  ⟨h.1, fun i hi => (h.2 i hi).congr (e i (h.1 ▸ hi))⟩
theorem rows (h : Grid v m n g) : Rows v ((List.range m).map fun i => (List.range n).map (g i)) :=
  List.forall₂_iff_get.2 ⟨by simpa using h.1, fun i h1 h2 => by simpa [Fn] using h.2 i h1⟩
theorem of_rows {x : List (List F)} (h : Rows v x) (s : Glaze.Argument.Sized x m n) : Grid v m n fun i j => (x.getD i []).getD j 0 := by
  obtain ⟨h1, h2⟩ := List.forall₂_iff_get.1 h
  refine ⟨h1.trans s.1, fun i hi => ?_⟩
  have hi' : i < x.length := h1 ▸ hi
  simp only [List.getD_eq_getElem _ _ hi']
  exact Fn.holds' (h2 i hi hi') (s.2 _ (List.getElem_mem hi'))
theorem set (h : Grid v m n g) (i : ℕ) {w : Fps} {a : ℕ → F} (e : Fn w.val n a) : Grid (v.set i w) m n (Function.update g i a) :=
  ⟨by simpa using h.1, fun j hj => by
    have hj' : j < v.length := by simpa using hj
    rw [List.getElem_set]
    split
    · rename_i q; subst q; simpa using e
    · rename_i q; rw [Function.update_of_ne (Ne.symm q)]; exact h.2 j hj'⟩
theorem push (h : Grid v m n g) {w : Fps} (e : Fn w.val n (g m)) : Grid (v ++ [w]) (m + 1) n g :=
  ⟨by simp [h.1], fun j hj => by
    by_cases q : j < v.length
    · rw [List.getElem_append_left q]; exact h.2 j q
    · have : j = m := by have := h.1; simp at hj; omega
      subst this; rw [List.getElem_append_right (by omega)]; simpa using e⟩
theorem nil : Grid [] 0 n g := ⟨rfl, nofun⟩
end Grid
theorem Rows.at {v : List Fps} {x : List (List F)} (h : Rows v x) {i : ℕ} (hi : i < v.length) : Holds v[i].val (x.getD i []) := by
  obtain ⟨h1, h2⟩ := List.forall₂_iff_get.1 h
  rw [List.getD_eq_getElem _ _ (h1 ▸ hi)]
  exact h2 i hi (h1 ▸ hi)

end Refine.GlazeJoined
