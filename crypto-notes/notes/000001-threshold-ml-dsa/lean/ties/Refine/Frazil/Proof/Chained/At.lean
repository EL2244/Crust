import Refine.Frazil.Proof.Chained.If
import Rust.SeedEngineRun.Funs
import Rust.Std.SpecLoop
/-! # One entry of a vector stays -/
namespace Refine.Frazil.Chained
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
structure At (w : ℕ) (D : Option store.Data) (v : alloc.vec.Vec store.Data) : Prop where
  eq : v.val[w]? = D
theorem idx {α : Type} (v : alloc.vec.Vec α) (i : Usize) :
    If (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i) fun y => v.val[i.val]? = some y := by
  rw [alloc.vec.Vec.index_slice_index]
  by_cases h : i.val < v.val.length
  · exact (If.of (alloc.vec.Vec.index_usize_spec v i h)).mono fun _ e => by rw [e]; simp [h]
  · exact If.intro fun _ e => by simp [alloc.vec.Vec.index_usize, List.getElem?_eq_none (Nat.le_of_not_lt h)] at e
theorem idx_mut {α : Type} (v : alloc.vec.Vec α) (i : Usize) :
    If (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i) fun r =>
      v.val[i.val]? = some r.1 ∧ ∀ y, (r.2 y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  by_cases h : i.val < v.val.length
  · exact (If.of (alloc.vec.Vec.index_mut_usize_spec v i h)).mono fun ⟨_, _⟩ ⟨a, b⟩ => by subst a b; simp [h]
  · exact If.intro fun _ e => by
      simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, List.getElem?_eq_none (Nat.le_of_not_lt h)] at e
theorem range_if (it : Stretch .Usize) : If (core.iter.range.IteratorRange.next core.iter.range.StepUsize it) fun r =>
    (if it.start.val < it.end.val then r.1 = some it.start ∧ r.2.start.val = it.start.val + 1 else r.1 = none ∧ r.2.start = it.start) ∧
      r.2.end = it.end := (If.of (stepsSize it)).mono fun ⟨_, _⟩ h => h
variable [X : seed_engine.Ext] {w : ℕ} {D : Option store.Data}
theorem mut_at {v : alloc.vec.Vec store.Data} {i : Usize} (h : At w D v) (ne : i.val ≠ w) :
    If (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data) v i) fun r => ∀ y, At w D (r.2 y) :=
  (idx_mut v i).mono fun _ t y => ⟨by rw [t.2, List.getElem?_set_ne ne]; exact h.eq⟩
theorem terms_form_loop0_at {x : store.Store} (h : At w D x.points) (a0 a2 a3 a4) :
    If (terms.form_loop0 a0 x a2 a3 a4) fun r => At w D r.1.points := by
  unfold terms.form_loop0
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop1_at {x : store.Store} (h : At w D x.points) (a0 a2 a3 a4) :
    If (terms.form_loop1 a0 x a2 a3 a4) fun r => At w D r.1.points := by
  unfold terms.form_loop1
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop1.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop2_at {x : store.Store} (h : At w D x.points) (a0 a2 a3 a4) :
    If (terms.form_loop2 a0 x a2 a3 a4) fun r => At w D r.1.points := by
  unfold terms.form_loop2
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop2.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop3_at {x : store.Store} (h : At w D x.points) (a0 a2 a3 a4) :
    If (terms.form_loop3 a0 x a2 a3 a4) fun r => At w D r.1.points := by
  unfold terms.form_loop3
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop3.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop4_at {x : store.Store} (h : At w D x.points) (a0 a2 a3 a4) :
    If (terms.form_loop4 a0 x a2 a3 a4) fun r => At w D r.1.points := by
  unfold terms.form_loop4
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop4.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop6_at {x : store.Store} (h : At w D x.points) (a0 a2 a3 a4 a5) :
    If (terms.form_loop6 a0 x a2 a3 a4 a5) fun r => At w D r.1.points := by
  unfold terms.form_loop6
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop6.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop7_at {x : store.Store} (h : At w D x.points) (a0 a2 a3 a4) :
    If (terms.form_loop7 a0 x a2 a3 a4) fun r => At w D r.1.points := by
  unfold terms.form_loop7
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop7.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop8_at {x : store.Store} (h : At w D x.points) (a0 a2 a3 a4) :
    If (terms.form_loop8 a0 x a2 a3 a4) fun r => At w D r.1.points := by
  unfold terms.form_loop8
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop8.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop9_at {x : store.Store} (h : At w D x.points) (a0 a2 a3 a4) :
    If (terms.form_loop9 a0 x a2 a3 a4) fun r => At w D r.1.points := by
  unfold terms.form_loop9
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop9.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop10_at {x : store.Store} (h : At w D x.points) (a0 a2 a3 a4) :
    If (terms.form_loop10 a0 x a2 a3 a4) fun r => At w D r.1.points := by
  unfold terms.form_loop10
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop10.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop11_at {x : store.Store} (h : At w D x.points) (a0 a2 a3 a4) :
    If (terms.form_loop11 a0 x a2 a3 a4) fun r => At w D r.1.points := by
  unfold terms.form_loop11
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop11.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop12_at {x : store.Store} (h : At w D x.points) (a0 a2 a3 a4) :
    If (terms.form_loop12 a0 x a2 a3 a4) fun r => At w D r.1.points := by
  unfold terms.form_loop12
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop12.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop13_at {x : store.Store} (h : At w D x.points) (a0 a2 a3 a4) :
    If (terms.form_loop13 a0 x a2 a3 a4) fun r => At w D r.1.points := by
  unfold terms.form_loop13
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop13.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop14_at {x : store.Store} (h : At w D x.points) (a0 a2 a3 a4) :
    If (terms.form_loop14 a0 x a2 a3 a4) fun r => At w D r.1.points := by
  unfold terms.form_loop14
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop14.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem form_at {x : store.Store} (h : At w D x.points) {i : Usize} (ne : i.val ≠ w) (p e me) :
    If (terms.form p x i e me) fun r => At w D r.2.points := by
  unfold terms.form
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | exact If.done (by apply_assumption -exfalso -symm)
    | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact terms_form_loop0_at (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop0_at (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop1_at (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop1_at (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop2_at (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop2_at (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop3_at (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop3_at (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop4_at (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop4_at (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop6_at (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop6_at (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop7_at (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop7_at (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop8_at (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop8_at (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop9_at (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop9_at (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop10_at (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop10_at (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop11_at (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop11_at (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop12_at (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop12_at (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop13_at (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop13_at (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop14_at (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop14_at (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible refine If.next (mut_at (by with_unfolding_all first | assumption | apply_assumption -exfalso -symm) (by assumption)) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.pairs fun _ _ _ => ?_
    | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem form_loop_at {x : store.Store} (h : At w D x.points) {all : alloc.vec.Vec Usize} (ne : ∀ i ∈ all.val, i.val ≠ w) (it p i s left) :
    If (run.Run.form_loop it p i s x all left) fun r => At w D r.1.points := by
  unfold run.Run.form_loop
  refine If.loop _ (fun s => At w D s.2.1.points) _ (fun ⟨_, _, _⟩ h => ?_) _ h
  unfold run.Run.form_loop.body
  dsimp only
  refine If.skip fun ⟨o, _⟩ => ?_
  cases o
  · exact If.done h
  refine If.next (idx ..) fun j hj => If.next (form_at h (ne j (List.mem_of_getElem? hj)) ..) fun _ _ => ?_
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | exact If.done (by apply_assumption -exfalso -symm)
    | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.pairs fun _ _ _ => ?_
    | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem message_loop_at {x : store.Store} (h : At w D x.points) {v : alloc.vec.Vec (alloc.vec.Vec Usize)} (ne : ∀ l ∈ v.val, ∀ i ∈ l.val, i.val ≠ w)
    (it i) : If (run.Run.message_loop it i x v) fun r => At w D r.points := by
  unfold run.Run.message_loop
  refine If.loop _ (fun s => At w D s.2.points) _ (fun ⟨_, _⟩ h => ?_) _ h
  unfold run.Run.message_loop.body
  dsimp only
  refine If.skip fun ⟨o, _⟩ => ?_
  cases o
  · exact If.done h
  exact If.next (idx ..) fun l hl => If.next (idx ..) fun j hj =>
    If.next (mut_at h (ne l (List.mem_of_getElem? hl) j (List.mem_of_getElem? hj))) fun ⟨_, _⟩ t => If.done (t _)
theorem finish_loop_at {x : store.Store} (h : At w D x.points) (it : Stretch .Usize) (lt : w < it.start.val) :
    If (run.Run.finish_loop it x) fun r => At w D r.points := by
  unfold run.Run.finish_loop
  refine If.loop _ (fun s => At w D s.2.points ∧ w < s.1.start.val) _ (fun ⟨_, _⟩ h => ?_) _ ⟨h, lt⟩
  unfold run.Run.finish_loop.body
  dsimp only
  refine If.next (range_if _) ?_
  rintro ⟨o, it'⟩ ⟨t, -⟩
  have := h.2
  split at t <;> obtain ⟨rfl, t⟩ := t
  · exact If.next (mut_at h.1 (by dsimp only at *; omega)) fun ⟨_, _⟩ u => If.skip fun ⟨_, _⟩ => If.done ⟨u _, by dsimp only at *; omega⟩
  · exact If.done h.1
theorem take_place_loop_at {x : store.Store} (h : At w D x.points) {v : alloc.vec.Vec (program.Wire × program.Wire)}
    (ne : ∀ y ∈ v.val, y.1.val ≠ w ∧ y.2.val ≠ w) (it r shown) : If (run.Run.take_place_loop it x r v shown) fun r => At w D r.points := by
  unfold run.Run.take_place_loop
  refine If.loop _ (fun s => At w D s.2.points) _ (fun ⟨_, _⟩ h => ?_) _ h
  unfold run.Run.take_place_loop.body
  dsimp only
  refine If.skip fun ⟨o, _⟩ => ?_
  cases o
  · exact If.done h
  refine If.next (idx ..) fun ⟨a, b⟩ hy => ?_
  obtain ⟨n1, n2⟩ := ne _ (List.mem_of_getElem? hy)
  exact If.next (mut_at h n1) fun ⟨_, _⟩ t => If.skip fun _ => If.next (mut_at (t _) n2) fun ⟨_, _⟩ u => If.done (u _)
theorem loop_publics {x : store.Store} (h : At w D x.publics) (it r v shown) : If (run.Run.take_place_loop it x r v shown) fun r => At w D r.publics := by
  unfold run.Run.take_place_loop
  refine If.loop _ (fun s => At w D s.2.publics) _ (fun s h => ?_) _ h
  unfold run.Run.take_place_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | exact If.done (by apply_assumption -exfalso -symm)
    | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.pairs fun _ _ _ => ?_
    | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem take_place_points {x : run.Run} (h : At w D x.store.points) {p : Usize} (ne : ∀ s ∈ x.plan.steps.val[p.val]?,
    (∀ m, s.mask = some m → m.val ≠ w) ∧ (∀ m, s.out = some m → m.val ≠ w) ∧ ∀ y ∈ s.also.val, y.1.val ≠ w ∧ y.2.val ≠ w) (b t c) :
    If (run.Run.take_place x p b t c) fun r => At w D r.2.1.store.points := by
  unfold run.Run.take_place
  refine If.next (idx ..) fun s hs => If.skip fun ⟨_, _, _⟩ => If.skip fun _ => ?_
  obtain ⟨h1, h2, h3⟩ := ne s hs
  split
  swap
  · exact If.skip fun _ => If.done h
  refine If.pair fun _ _ _ => If.next (P := fun y => At w D y.1.points) ?_ fun ⟨_, _, _, _, _⟩ u =>
    If.next (take_place_loop_at u h3 ..) fun _ u1 => If.next (P := fun y => At w D y.points) ?_ fun _ u2 => ?_
  · split
    · exact If.done h
    refine If.next (P := fun y => At w D y.1.points) ?_ fun ⟨_, _, _, _, _⟩ u => If.done u
    split
    · exact If.done h
    refine If.next (mut_at h (h1 _ ‹_›)) fun _ u => If.pair fun _ _ e => ?_
    cases e
    refine If.next (P := fun y => At w D y.1) ?_ fun ⟨_, _, _⟩ u' =>
      If.skip fun _ => If.next (mut_at u' (h2 _ ‹_›)) fun ⟨_, _⟩ u3 => If.skip fun ⟨_, _⟩ => If.done (u3 _)
    split <;> first | exact If.done (u _) | exact If.skip fun _ => If.done (u _)
  · split
    · exact If.done u1
    · exact If.skip fun ⟨_, _⟩ => If.done u1
  · repeat' first | exact If.done u2 | exact If.skip fun ⟨_, _⟩ => If.done u2 | split | refine If.skip fun _ => ?_ | dsimp only
theorem take_part_points {x : run.Run} (h : At w D x.store.points) {p : Usize} (ne : ∀ s ∈ x.plan.steps.val[p.val]?,
    (∀ m, s.mask = some m → m.val ≠ w) ∧ (∀ m, s.out = some m → m.val ≠ w)) (b t c) :
    If (run.parts.Run.take_part x p b t c) fun r => At w D r.2.1.store.points := by
  unfold run.parts.Run.take_part
  refine If.next (idx ..) fun s hs => ?_
  obtain ⟨h1, h2⟩ := ne s hs
  split
  · exact If.done h
  split
  · exact If.done h
  have n := h2 _ ‹_›
  refine If.next (mut_at h (h1 _ ‹_›)) fun ⟨_, _⟩ u => ?_
  repeat' first
    | exact If.done (u _) | (refine If.next (mut_at (u _) n) fun ⟨_, _⟩ v => ?_; exact If.done (v _))
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | dsimp only | refine If.skip fun _ => ?_ | split
theorem take_place_publics {x : run.Run} (h : At w D x.store.publics) {p : Usize} (ne : ∀ s ∈ x.plan.steps.val[p.val]?,
    (∀ m, s.public = some m → m.val ≠ w) ∧ ∀ m, s.voids = some m → m.val ≠ w) (b t c) :
    If (run.Run.take_place x p b t c) fun r => At w D r.2.1.store.publics := by
  unfold run.Run.take_place
  refine If.next (idx ..) fun s hs => If.skip fun ⟨_, _, _⟩ => If.skip fun _ => ?_
  obtain ⟨h1, h2⟩ := ne s hs
  split
  swap
  · exact If.skip fun _ => If.done h
  refine If.pair fun _ _ _ => If.next (P := fun y => At w D y.1.publics) ?_ fun ⟨_, _, _, _, _⟩ u =>
    If.next (loop_publics u ..) fun _ u1 => If.next (P := fun y => At w D y.publics) ?_ fun _ u2 => ?_
  · split
    · exact If.done h
    refine If.next (P := fun y => At w D y.1.publics) ?_ fun ⟨_, _, _, _, _⟩ u => If.done u
    split
    · exact If.done h
    exact If.skip fun ⟨_, _⟩ => If.pair fun _ _ _ => If.skip fun ⟨_, _, _⟩ => If.skip fun _ => If.skip fun ⟨_, _⟩ => If.skip fun ⟨_, _⟩ => If.done h
  · split
    · exact If.done u1
    · exact If.next (mut_at u1 (h2 _ ‹_›)) fun ⟨_, _⟩ v => If.done (v _)
  · split
    · exact If.skip fun ⟨_, _⟩ => If.done u2
    have v := mut_at u2 (h1 _ ‹_›)
    repeat' first | exact If.done u2 | exact If.next v fun ⟨_, _⟩ v => If.done (v _) | split | refine If.skip fun _ => ?_ | dsimp only

end Refine.Frazil.Chained
