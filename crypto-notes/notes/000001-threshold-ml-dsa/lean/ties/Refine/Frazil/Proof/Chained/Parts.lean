import Refine.Frazil.Proof.Chained.If
import Rust.SeedEngineRun.Funs
/-! # What the steps on parts and on claims by slot change -/
namespace Refine.Frazil.Chained
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
variable [X : seed_engine.Ext]
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-- A place of a part changes points alone. -/
theorem take_part_shape (x : run.Run) (p b t c) :
    If (run.parts.Run.take_part x p b t c) fun r => ∃ v, r.2.1 = { x with store := { x.store with points := v } } := by
  unfold run.parts.Run.take_part
  repeat' first
    | exact If.done ⟨_, rfl⟩ | exact If.done (by assumption) | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | dsimp only | refine If.skip fun _ => ?_ | split
theorem hand_slots_loop_shape (s : store.Store) (it b0 b1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27) :
    If (run.spread.Run.hand_slots_loop it b0 b1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 s a26 a27)
      fun r => ∃ v, r = { s with handed := v } := by
  unfold run.spread.Run.hand_slots_loop
  refine If.loop _ (fun y => ∃ v, y.2 = { s with handed := v }) _ ?_ _ ⟨_, rfl⟩
  rintro ⟨_, _⟩ ⟨_, rfl⟩
  unfold run.spread.Run.hand_slots_loop.body
  repeat' first
    | exact If.done ⟨_, rfl⟩ | exact If.done (by assumption) | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | dsimp only | refine If.skip fun _ => ?_ | split
/-- The claims by slot change the points that are handed in alone. -/
theorem hand_slots_shape (x : run.Run) (i) :
    If (run.spread.Run.hand_slots x i) fun r => ∃ v, r = { x with store := { x.store with handed := v } } := by
  unfold run.spread.Run.hand_slots
  refine If.skip fun _ => If.skip fun _ => If.next (P := fun y => ∃ v, y = { x.store with handed := v }) ?_ ?_
  ·
    repeat' first
      | exact If.done ⟨_, rfl⟩ | exact If.done (by assumption) | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
      | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
      | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
      | dsimp only | refine If.skip fun _ => ?_ | split
  rintro _ ⟨_, rfl⟩
  refine If.skip fun _ => If.next (hand_slots_loop_shape ..) ?_
  rintro _ ⟨_, rfl⟩
  exact If.done ⟨_, rfl⟩
/-- The room for lists and the seal change the lists and the sum of tags alone. -/
theorem room_shape (x : run.Run) : If (run.sealed.Run.room_for_lists x) fun r => ∃ v, r = { x with lists := v } := by
  unfold run.sealed.Run.room_for_lists
  repeat' first
    | exact If.done ⟨_, rfl⟩ | exact If.done (by assumption) | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | dsimp only | refine If.skip fun _ => ?_ | split
theorem seal_shape (x : run.Run) (k o) : If (run.sealed.Run.seal x k o) fun r => ∃ z, r.1 = { x with sum := z } := by
  unfold run.sealed.Run.seal
  iterate 5 refine If.skip fun _ => ?_
  refine If.skip fun ⟨_, _⟩ => ?_
  repeat' first
    | exact If.done ⟨_, rfl⟩ | exact If.done (by assumption) | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | dsimp only | refine If.skip fun _ => ?_ | split
/-- The end of a firm run changes its firm state alone, and a run that is not firm stays so. -/
theorem stop_firm_shape (x : run.Run) : If (run.firm.Run.stop_firm x) fun r => ∃ f, r = { x with firm := f } ∧ (x.firm = none → f = none) := by
  unfold run.firm.Run.stop_firm
  split
  · exact If.done ⟨x.firm, rfl, id⟩
  · rename_i e
    exact If.skip fun _ => If.skip fun _ => If.done ⟨_, rfl, fun c => by cases e.symm.trans c⟩
theorem hand_loop_shape (s : store.Store) (it p r v x d me) : If (run.firm.hand_loop it p r v x s d me) fun r => ∃ v, r = { s with handed := v } := by
  unfold run.firm.hand_loop
  refine If.loop _ (fun y => ∃ v, y.2 = { s with handed := v }) _ ?_ _ ⟨_, rfl⟩
  rintro ⟨_, _⟩ ⟨_, rfl⟩
  unfold run.firm.hand_loop.body
  repeat' first
    | exact If.done ⟨_, rfl⟩ | exact If.done (by assumption) | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | dsimp only | refine If.skip fun _ => ?_ | split
theorem hand_shape (s : store.Store) (p t x y) : If (run.firm.hand p t x s y) fun r => ∃ v, r = { s with handed := v } := by
  obtain ⟨_, _⟩ := y
  unfold run.firm.hand
  refine If.skip fun _ => If.next (P := fun y => ∃ v, y = { s with handed := v }) ?_ ?_
  ·
    repeat' first
      | exact If.done ⟨_, rfl⟩ | exact If.done (by assumption) | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
      | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
      | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
      | dsimp only | refine If.skip fun _ => ?_ | split
  rintro _ ⟨_, rfl⟩
  exact (hand_loop_shape ..).mono fun _ ⟨_, e⟩ => ⟨_, e⟩
theorem hand_all_shape (s : store.Store) (it p me d v) : If (run.firm.Run.prepare_firm_loop1 it p me d s v) fun r => ∃ v, r = { s with handed := v } := by
  unfold run.firm.Run.prepare_firm_loop1
  refine If.loop _ (fun y => ∃ v, y.2 = { s with handed := v }) _ ?_ _ ⟨_, rfl⟩
  rintro ⟨_, _⟩ ⟨_, rfl⟩
  unfold run.firm.Run.prepare_firm_loop1.body
  refine If.skip fun ⟨o, _⟩ => ?_
  cases o
  · exact If.done ⟨_, rfl⟩
  refine If.skip fun _ => If.skip fun ⟨_, _, _⟩ => If.skip fun _ => If.skip fun ⟨_, _, _⟩ => If.skip fun _ => If.skip fun ⟨_, _, _⟩ =>
    If.next (hand_shape ..) ?_
  rintro _ ⟨_, rfl⟩
  exact If.done ⟨_, rfl⟩
/-- The work of a firm run before a message changes its firm state and the points that are handed in alone. -/
theorem prepare_firm_shape (x : run.Run) : If (run.firm.Run.prepare_firm x) fun r =>
    ∃ v f, r = { x with store := { x.store with handed := v }, firm := f } ∧ (x.firm = none → f = none) := by
  unfold run.firm.Run.prepare_firm
  split
  · exact If.done ⟨x.store.handed, x.firm, rfl, id⟩
  · rename_i e
    refine If.skip fun _ => If.skip fun _ => If.next (hand_all_shape ..) ?_
    rintro _ ⟨_, rfl⟩
    exact If.done ⟨_, _, rfl, fun c => by cases e.symm.trans c⟩
/-- A call on a run that is not firm takes the plain branch. -/
theorem If.plain {α : Type} {x : run.Run} (f : x.firm = none) {a b : Result α} {P : α → Prop} (h : If b P) :
    If (if core.option.Option.is_some x.firm = true then a else b) P := by
  rw [f, if_neg (by simp)]; exact h

end Refine.Frazil.Chained
