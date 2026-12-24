import Refine.LargeEngine.Statement.Check
import Rust.Std.Spec
/-! # Lists that a loop walks from the front -/
noncomputable section
namespace Refine.LargeEngine.Checks
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
open seed_engine (Abort)
open Common (Bytes)

variable {α β σ τ : Type} {R : α → β → Prop}

theorem mapM_some {f : α → Option β} : ∀ {l : List α} {m : List β}, l.mapM f = some m → List.Forall₂ (fun a b => f a = some b) l m
  | [], m, h => by
    obtain rfl : [] = m := by simpa using h
    exact .nil
  | a :: l, m, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨k, e', h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl : b :: k = m := by simpa using h
    exact .cons e (mapM_some e')
theorem snoc {l : List α} {m : List β} {x : α} {y : β} (h : List.Forall₂ R l m) (p : R x y) : List.Forall₂ R (l ++ [x]) (m ++ [y]) :=
  List.rel_append h (.cons p .nil)
/-- The item after the front a, and its replacement. -/
theorem mid {y : β} {b : List β} : ∀ {a : List β} {l : List α}, List.Forall₂ R l (a ++ y :: b) → ∃ h : a.length < l.length, R l[a.length] y ∧
    ∀ x z, R x z → List.Forall₂ R (l.set a.length x) (a ++ [z] ++ b)
  | [], _, .cons p h => ⟨by simp, p, fun _ _ q => .cons q h⟩
  | _ :: a, _, .cons p h => by
    obtain ⟨e, q, r⟩ := mid (a := a) h
    exact ⟨by simpa using e, q, fun x z s => .cons p (r x z s)⟩
theorem mid_getD {l : List β} {a b : List α} {x : α} (h : List.Forall₂ R (a ++ x :: b) l) (d : β) :
    a.length < l.length ∧ R x (l.getD a.length d) := by
  obtain ⟨e, p, -⟩ := mid (R := flip R) h.flip
  exact ⟨e, by rwa [List.getD_eq_getElem _ _ e]⟩
theorem slice_at {s : Slice α} {m : List β} (h : List.Forall₂ R s.val m) {i : Usize} (hi : i.val < m.length) (d : β) :
    Slice.index_usize s i ⦃ x => R x (m.getD i.val d) ⦄ := by
  have e := h.length_eq
  refine spec_mono (Slice.index_usize_spec s i (by scalar_tac)) fun x p => ?_
  rw [p, List.getD_eq_getElem _ _ hi]
  exact (List.forall₂_iff_get.1 h).2 _ (by omega) hi
section
variable {v : alloc.vec.Vec α} {a b : List β} {y : β} (h : List.Forall₂ R v.val (a ++ y :: b)) {i : Usize} (hi : i.val = a.length)
include h hi
theorem vec_at : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x => R x y ⦄ := by
  obtain ⟨e, p, -⟩ := mid h
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (alloc.vec.Vec.index_usize_spec v i (by scalar_tac)) fun x q => by simpa only [q, hi] using p
theorem vec_lend : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x back => R x y ∧
    ∀ x' z, R x' z → List.Forall₂ R (back x').val (a ++ [z] ++ b) ⦄ := by
  obtain ⟨e, p, r⟩ := mid h
  rw [alloc.vec.Vec.index_mut_slice_index]
  refine spec_mono (alloc.vec.Vec.index_mut_usize_spec v i (by scalar_tac)) ?_
  rintro ⟨x, back⟩ ⟨rfl, rfl⟩
  exact ⟨by simpa only [hi] using p, fun x' z q => by simpa [hi] using r x' z q⟩
end
theorem vec_push {v : alloc.vec.Vec α} {m : List β} {x : α} {y : β} (h : List.Forall₂ R v.val m) (p : R x y) (hm : m.length < Usize.max) :
    alloc.vec.Vec.push v x ⦃ w => List.Forall₂ R w.val (m ++ [y]) ⦄ :=
  spec_mono (alloc.vec.Vec.push_spec v x (h.length_eq ▸ hm)) fun w e => by rw [e]; exact snoc h p
theorem next_index {i : Usize} {n : ℕ} (hi : i.val ≤ n) (hn : n < Usize.max) : (i + 1#usize : Result Usize) ⦃ r => r.val = i.val + 1 ⦄ :=
  spec_mono (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) fun _ p => by simpa using p
/-- A loop on the places of the list c. The invariant reads the items before and from the place. -/
theorem list_loop (c : List β) (body : Span × σ → Result (ControlFlow (Span × σ) τ)) (I : List β → List β → σ → Prop) (post : τ → Prop)
    (n : Usize) (s : σ) (hn : n.val = c.length) (h0 : I [] c s)
    (hs : ∀ (i : Usize) it it' s a y b, c = a ++ y :: b → i.val = a.length → a.length < Usize.max → nextOf it = ok (some i, it') →
      I a (y :: b) s → body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (a ++ [y]) b s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I c [] s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun k s => I (c.take k) (c.drop k) s) post _ n s (by simp) (by simpa using h0) ?_ ?_
  · intro i it it' s hi nx h
    have lt : i.val < c.length := hn ▸ hi
    have len : (c.take i.val).length = i.val := by simp; omega
    rw [List.drop_eq_getElem_cons lt] at h
    rw [List.take_succ_eq_append_getElem lt]
    exact hs i it it' s _ _ _ (by simp) len.symm (by scalar_tac) nx h
  · intro it it' s nx h
    exact hd it it' s nx (by simpa [hn] using h)
theorem range_mid {n y : ℕ} {a b : List ℕ} (h : List.range n = a ++ y :: b) : y = a.length ∧ y < n := by
  have l : a.length < n := by have := congrArg List.length h; simp at this; omega
  have := congrArg (·[a.length]?) h
  simp [l] at this
  omega

end Refine.LargeEngine.Checks
