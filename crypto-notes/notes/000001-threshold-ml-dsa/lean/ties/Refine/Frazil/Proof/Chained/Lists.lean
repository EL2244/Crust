import Refine.Frazil.Proof.Chained.Parts
/-! # The calls that keep the lists of dropped and of waiting wires -/
namespace Refine.Frazil.Chained
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
variable [X : seed_engine.Ext] {T : Type} {v : alloc.vec.Vec (alloc.vec.Vec Usize)}
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
theorem stop_firm_drp {x : run.Run} (h : x.dropped = v) : If (run.firm.Run.stop_firm x) fun r => r.dropped = v :=
  (stop_firm_shape x).mono fun _ ⟨_, e, _⟩ => by rw [e]; exact h
theorem prepare_firm_drp {x : run.Run} (h : x.dropped = v) : If (run.firm.Run.prepare_firm x) fun r => r.dropped = v :=
  (prepare_firm_shape x).mono fun _ ⟨_, _, e, _⟩ => by rw [e]; exact h
theorem room_drp {x : run.Run} (h : x.dropped = v) : If (run.sealed.Run.room_for_lists x) fun r => r.dropped = v :=
  (room_shape x).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem seal_drp {x : run.Run} (h : x.dropped = v) (k o) : If (run.sealed.Run.seal x k o) fun r => r.1.dropped = v :=
  (seal_shape x k o).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem stop_firm_wai {x : run.Run} (h : x.waiting = v) : If (run.firm.Run.stop_firm x) fun r => r.waiting = v :=
  (stop_firm_shape x).mono fun _ ⟨_, e, _⟩ => by rw [e]; exact h
theorem prepare_firm_wai {x : run.Run} (h : x.waiting = v) : If (run.firm.Run.prepare_firm x) fun r => r.waiting = v :=
  (prepare_firm_shape x).mono fun _ ⟨_, _, e, _⟩ => by rw [e]; exact h
theorem room_wai {x : run.Run} (h : x.waiting = v) : If (run.sealed.Run.room_for_lists x) fun r => r.waiting = v :=
  (room_shape x).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem seal_wai {x : run.Run} (h : x.waiting = v) (k o) : If (run.sealed.Run.seal x k o) fun r => r.1.waiting = v :=
  (seal_shape x k o).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem run_Run_stop_drp {x : run.Run} (h : x.dropped = v) :
    If (run.Run.stop x) fun r => r.dropped = v := by
  unfold run.Run.stop
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact stop_firm_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (stop_firm_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_ends_drp {x : run.Run} (h : x.dropped = v) (a1 : core.result.Result T Abort) :
    If (run.Run.ends x a1) fun r => r.2.dropped = v := by
  unfold run.Run.ends
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_stop_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_stop_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_term_drp {x : run.Run} (h : x.dropped = v) (a1 a2 a3) :
    If (run.Run.term x a1 a2 a3) fun r => r.2.dropped = v := by
  unfold run.Run.term
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_weight_drp {x : run.Run} (h : x.dropped = v) (a1 a2) :
    If (run.Run.weight x a1 a2) fun r => r.2.dropped = v := by
  unfold run.Run.weight
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_first_part_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.Run.first_part x a1) fun r => r.2.dropped = v := by
  unfold run.Run.first_part
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_term_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_term_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_weight_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_weight_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_add_further_drp {x : run.Run} (h : x.dropped = v) (a1 a2 a3) :
    If (run.Run.add_further x a1 a2 a3) fun r => r.1.dropped = v := by
  unfold run.Run.add_further
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_weight_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_weight_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_part_loop_drp {x : run.Run} (h : x.dropped = v) (a0 a2 a3) :
    If (run.Run.part_loop a0 x a2 a3) fun r => r.1.dropped = v := by
  unfold run.Run.part_loop
  refine If.loop _ (fun s => s.2.1.dropped = v) _ (fun s h => ?_) _ h
  unfold run.Run.part_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_add_further_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_add_further_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_part_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.Run.part x a1) fun r => r.2.dropped = v := by
  unfold run.Run.part
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_first_part_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_first_part_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_part_loop_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_part_loop_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_gather_drp {x : run.Run} (h : x.dropped = v) (a1 a2) :
    If (run.Run.gather x a1 a2) fun r => r.2.1.dropped = v := by
  unfold run.Run.gather
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_part_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_part_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_gather_all_loop_drp {x : run.Run} (h : x.dropped = v) (a0 a2) :
    If (run.Run.gather_all_loop a0 x a2) fun r => r.2.1.dropped = v := by
  unfold run.Run.gather_all_loop
  refine If.loop _ (fun s => s.2.1.dropped = v) _ (fun s h => ?_) _ h
  unfold run.Run.gather_all_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_gather_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_gather_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_gather_all_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.Run.gather_all x a1) fun r => r.2.1.dropped = v := by
  unfold run.Run.gather_all
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_gather_all_loop_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_gather_all_loop_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_places_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.Run.places x a1) fun r => r.2.dropped = v := by
  unfold run.Run.places
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact room_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (room_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_gather_all_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_gather_all_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_judge_drp {x : run.Run} (h : x.dropped = v) (a1 a2 a3) :
    If (run.after.Run.judge x a1 a2 a3) fun r => r.1.dropped = v := by
  unfold run.after.Run.judge
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_weight_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_weight_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_round_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.after.Run.round x a1) fun r => r.2.dropped = v := by
  unfold run.after.Run.round
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact seal_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (seal_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_places_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_places_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_judge_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_judge_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_all_tested_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.Run.all_tested x a1) fun r => r.2.dropped = v := by
  unfold run.Run.all_tested
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_verdict_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.Run.verdict x a1) fun r => r.2.dropped = v := by
  unfold run.Run.verdict
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_weight_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_weight_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_all_tested_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_all_tested_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_next_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.Run.next x a1) fun r => r.2.dropped = v := by
  unfold run.Run.next
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_round_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_round_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_verdict_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_verdict_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_begin_ring_drp {x : run.Run} (h : x.dropped = v) (a1 a2) :
    If (run.after.Run.begin_ring x a1 a2) fun r => r.dropped = v := by
  unfold run.after.Run.begin_ring
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_begin_check_loop_drp {x : run.Run} (h : x.dropped = v) (a0 a2) :
    If (run.after.Run.begin_check_loop a0 x a2) fun r => r.dropped = v := by
  unfold run.after.Run.begin_check_loop
  refine If.loop _ (fun s => s.2.dropped = v) _ (fun s h => ?_) _ h
  unfold run.after.Run.begin_check_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_begin_ring_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_begin_ring_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_begin_check_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.after.Run.begin_check x a1) fun r => r.dropped = v := by
  unfold run.after.Run.begin_check
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_begin_check_loop_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_begin_check_loop_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_prepare_active_loop0_drp {x : run.Run} (h : x.dropped = v) (a0) :
    If (run.after.Run.prepare_active_loop0 a0 x) fun r => r.dropped = v := by
  unfold run.after.Run.prepare_active_loop0
  refine If.loop _ (fun s => s.2.dropped = v) _ (fun s h => ?_) _ h
  unfold run.after.Run.prepare_active_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_begin_check_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_begin_check_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_left_active_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.after.Run.left_active x a1) fun r => r.dropped = v := by
  unfold run.after.Run.left_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_level_active_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.after.Run.level_active x a1) fun r => r.dropped = v := by
  unfold run.after.Run.level_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_prepare_active_loop1_drp {x : run.Run} (h : x.dropped = v) (a0) :
    If (run.after.Run.prepare_active_loop1 a0 x) fun r => r.dropped = v := by
  unfold run.after.Run.prepare_active_loop1
  refine If.loop _ (fun s => s.2.dropped = v) _ (fun s h => ?_) _ h
  unfold run.after.Run.prepare_active_loop1.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_left_active_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_left_active_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_level_active_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_level_active_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_prepare_active_drp {x : run.Run} (h : x.dropped = v) :
    If (run.after.Run.prepare_active x) fun r => r.dropped = v := by
  unfold run.after.Run.prepare_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_prepare_active_loop0_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_prepare_active_loop0_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_prepare_active_loop1_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_prepare_active_loop1_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_form_drp {x : run.Run} (h : x.dropped = v) :
    If (run.Run.form x) fun r => r.2.dropped = v := by
  unfold run.Run.form
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_step_link_drp {x : run.Run} (h : x.dropped = v) :
    If (run.Run.step_link x) fun r => r.2.dropped = v := by
  unfold run.Run.step_link
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_batch_drp {x : run.Run} (h : x.dropped = v) :
    If (run.Run.batch x) fun r => r.dropped = v := by
  unfold run.Run.batch
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_hand_level_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.Run.hand_level x a1) fun r => r.dropped = v := by
  unfold run.Run.hand_level
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_hand_left_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.Run.hand_left x a1) fun r => r.dropped = v := by
  unfold run.Run.hand_left
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem hand_slots_drp {x : run.Run} (h : x.dropped = v) (i) : If (run.spread.Run.hand_slots x i) fun r => r.dropped = v :=
  (hand_slots_shape x i).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem run_Run_prepare_loop_drp {x : run.Run} (h : x.dropped = v) (a0) :
    If (run.Run.prepare_loop a0 x) fun r => r.dropped = v := by
  unfold run.Run.prepare_loop
  refine If.loop _ (fun s => s.2.dropped = v) _ (fun s h => ?_) _ h
  unfold run.Run.prepare_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_hand_level_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_hand_level_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_hand_left_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_hand_left_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact hand_slots_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (hand_slots_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_prepare_drp {x : run.Run} (h : x.dropped = v) :
    If (run.Run.prepare x) fun r => r.2.dropped = v := by
  unfold run.Run.prepare
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact prepare_firm_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (prepare_firm_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_prepare_active_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_prepare_active_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_form_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_form_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_step_link_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_step_link_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_batch_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_batch_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_prepare_loop_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_prepare_loop_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_prepared_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.Run.prepared x a1) fun r => r.2.dropped = v := by
  unfold run.Run.prepared
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_prepare_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_prepare_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_message_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.Run.message x a1) fun r => r.2.dropped = v := by
  unfold run.Run.message
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_next_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_next_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_prepared_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_prepared_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_send_drp {x : run.Run} (h : x.dropped = v) (f : x.firm = none) (a1) :
    If (run.Run.send x a1) fun r => r.2.dropped = v := by
  unfold run.Run.send
  refine If.plain f ?_
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_ends_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_ends_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_message_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_message_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_fold_active_drp {x : run.Run} (h : x.dropped = v) (a1 a2) :
    If (run.after.Run.fold_active x a1 a2) fun r => r.2.1.dropped = v := by
  unfold run.after.Run.fold_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_judged_drp {x : run.Run} (h : x.dropped = v) (a1 a2) :
    If (run.after.Run.judged x a1 a2) fun r => r.2.dropped = v := by
  unfold run.after.Run.judged
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_take_place_drp {x : run.Run} (h : x.dropped = v) (a1 a2 a3 a4) :
    If (run.Run.take_place x a1 a2 a3 a4) fun r => r.2.1.dropped = v := by
  unfold run.Run.take_place
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem take_part_drp {x : run.Run} (h : x.dropped = v) (p b t c) : If (run.parts.Run.take_part x p b t c) fun r => r.2.1.dropped = v :=
  (take_part_shape x p b t c).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem run_Run_take_places_loop_drp {x : run.Run} (h : x.dropped = v) (a0 a2 a3 a4 a5 a6) :
    If (run.Run.take_places_loop1 a0 x a2 a3 a4 a5 a6) fun r => r.2.1.dropped = v := by
  unfold run.Run.take_places_loop1
  refine If.loop _ (fun s => s.2.1.dropped = v) _ (fun s h => ?_) _ h
  unfold run.Run.take_places_loop1.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_take_place_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_take_place_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact take_part_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (take_part_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_take_places_drp {x : run.Run} (h : x.dropped = v) (a1 a2) :
    If (run.Run.take_places x a1 a2) fun r => r.2.1.dropped = v := by
  unfold run.Run.take_places
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_take_places_loop_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_take_places_loop_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_taken_drp {x : run.Run} (h : x.dropped = v) (a1) :
    If (run.Run.taken x a1) fun r => r.2.dropped = v := by
  unfold run.Run.taken
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_fold_active_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_fold_active_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_judged_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_judged_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_take_places_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_take_places_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_joined_drp {x : run.Run} (h : x.dropped = v) (a1 a2) :
    If (run.Run.joined x a1 a2) fun r => r.2.dropped = v := by
  unfold run.Run.joined
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_take_drp {x : run.Run} (h : x.dropped = v) (f : x.firm = none) (a1 a2) :
    If (run.Run.take x a1 a2) fun r => r.2.dropped = v := by
  unfold run.Run.take
  refine If.plain f ?_
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_ends_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_ends_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_taken_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_taken_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_joined_drp (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_joined_drp (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_stop_wai {x : run.Run} (h : x.waiting = v) :
    If (run.Run.stop x) fun r => r.waiting = v := by
  unfold run.Run.stop
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact stop_firm_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (stop_firm_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_ends_wai {x : run.Run} (h : x.waiting = v) (a1 : core.result.Result T Abort) :
    If (run.Run.ends x a1) fun r => r.2.waiting = v := by
  unfold run.Run.ends
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_stop_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_stop_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_fold_active_wai {x : run.Run} (h : x.waiting = v) (a1 a2) :
    If (run.after.Run.fold_active x a1 a2) fun r => r.2.1.waiting = v := by
  unfold run.after.Run.fold_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_judged_wai {x : run.Run} (h : x.waiting = v) (a1 a2) :
    If (run.after.Run.judged x a1 a2) fun r => r.2.waiting = v := by
  unfold run.after.Run.judged
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_take_place_wai {x : run.Run} (h : x.waiting = v) (a1 a2 a3 a4) :
    If (run.Run.take_place x a1 a2 a3 a4) fun r => r.2.1.waiting = v := by
  unfold run.Run.take_place
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem take_part_wai {x : run.Run} (h : x.waiting = v) (p b t c) : If (run.parts.Run.take_part x p b t c) fun r => r.2.1.waiting = v :=
  (take_part_shape x p b t c).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem run_Run_take_places_loop_wai {x : run.Run} (h : x.waiting = v) (a0 a2 a3 a4 a5 a6) :
    If (run.Run.take_places_loop1 a0 x a2 a3 a4 a5 a6) fun r => r.2.1.waiting = v := by
  unfold run.Run.take_places_loop1
  refine If.loop _ (fun s => s.2.1.waiting = v) _ (fun s h => ?_) _ h
  unfold run.Run.take_places_loop1.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_take_place_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_take_place_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact take_part_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (take_part_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_take_places_wai {x : run.Run} (h : x.waiting = v) (a1 a2) :
    If (run.Run.take_places x a1 a2) fun r => r.2.1.waiting = v := by
  unfold run.Run.take_places
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_take_places_loop_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_take_places_loop_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_taken_wai {x : run.Run} (h : x.waiting = v) (a1) :
    If (run.Run.taken x a1) fun r => r.2.waiting = v := by
  unfold run.Run.taken
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_fold_active_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_fold_active_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_judged_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_judged_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_take_places_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_take_places_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_joined_wai {x : run.Run} (h : x.waiting = v) (a1 a2) :
    If (run.Run.joined x a1 a2) fun r => r.2.waiting = v := by
  unfold run.Run.joined
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_take_wai {x : run.Run} (h : x.waiting = v) (f : x.firm = none) (a1 a2) :
    If (run.Run.take x a1 a2) fun r => r.2.waiting = v := by
  unfold run.Run.take
  refine If.plain f ?_
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_ends_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_ends_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_taken_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_taken_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_joined_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_joined_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_term_wai {x : run.Run} (h : x.waiting = v) (a1 a2 a3) :
    If (run.Run.term x a1 a2 a3) fun r => r.2.waiting = v := by
  unfold run.Run.term
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_weight_wai {x : run.Run} (h : x.waiting = v) (a1 a2) :
    If (run.Run.weight x a1 a2) fun r => r.2.waiting = v := by
  unfold run.Run.weight
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_first_part_wai {x : run.Run} (h : x.waiting = v) (a1) :
    If (run.Run.first_part x a1) fun r => r.2.waiting = v := by
  unfold run.Run.first_part
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_term_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_term_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_weight_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_weight_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_add_further_wai {x : run.Run} (h : x.waiting = v) (a1 a2 a3) :
    If (run.Run.add_further x a1 a2 a3) fun r => r.1.waiting = v := by
  unfold run.Run.add_further
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_weight_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_weight_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_part_loop_wai {x : run.Run} (h : x.waiting = v) (a0 a2 a3) :
    If (run.Run.part_loop a0 x a2 a3) fun r => r.1.waiting = v := by
  unfold run.Run.part_loop
  refine If.loop _ (fun s => s.2.1.waiting = v) _ (fun s h => ?_) _ h
  unfold run.Run.part_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_add_further_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_add_further_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_part_wai {x : run.Run} (h : x.waiting = v) (a1) :
    If (run.Run.part x a1) fun r => r.2.waiting = v := by
  unfold run.Run.part
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_first_part_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_first_part_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_part_loop_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_part_loop_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_gather_wai {x : run.Run} (h : x.waiting = v) (a1 a2) :
    If (run.Run.gather x a1 a2) fun r => r.2.1.waiting = v := by
  unfold run.Run.gather
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_part_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_part_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_gather_all_loop_wai {x : run.Run} (h : x.waiting = v) (a0 a2) :
    If (run.Run.gather_all_loop a0 x a2) fun r => r.2.1.waiting = v := by
  unfold run.Run.gather_all_loop
  refine If.loop _ (fun s => s.2.1.waiting = v) _ (fun s h => ?_) _ h
  unfold run.Run.gather_all_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_gather_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_gather_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_gather_all_wai {x : run.Run} (h : x.waiting = v) (a1) :
    If (run.Run.gather_all x a1) fun r => r.2.1.waiting = v := by
  unfold run.Run.gather_all
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_gather_all_loop_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_gather_all_loop_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_places_wai {x : run.Run} (h : x.waiting = v) (a1) :
    If (run.Run.places x a1) fun r => r.2.waiting = v := by
  unfold run.Run.places
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact room_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (room_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_gather_all_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_gather_all_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_judge_wai {x : run.Run} (h : x.waiting = v) (a1 a2 a3) :
    If (run.after.Run.judge x a1 a2 a3) fun r => r.1.waiting = v := by
  unfold run.after.Run.judge
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_weight_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_weight_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_round_wai {x : run.Run} (h : x.waiting = v) (a1) :
    If (run.after.Run.round x a1) fun r => r.2.waiting = v := by
  unfold run.after.Run.round
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact seal_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (seal_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_places_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_places_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_judge_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_judge_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_all_tested_wai {x : run.Run} (h : x.waiting = v) (a1) :
    If (run.Run.all_tested x a1) fun r => r.2.waiting = v := by
  unfold run.Run.all_tested
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_verdict_wai {x : run.Run} (h : x.waiting = v) (a1) :
    If (run.Run.verdict x a1) fun r => r.2.waiting = v := by
  unfold run.Run.verdict
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_weight_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_weight_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_all_tested_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_all_tested_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_next_wai {x : run.Run} (h : x.waiting = v) (a1) :
    If (run.Run.next x a1) fun r => r.2.waiting = v := by
  unfold run.Run.next
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_round_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_round_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_verdict_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_verdict_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_step_link_wai {x : run.Run} (h : x.waiting = v) :
    If (run.Run.step_link x) fun r => r.2.waiting = v := by
  unfold run.Run.step_link
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_batch_wai {x : run.Run} (h : x.waiting = v) :
    If (run.Run.batch x) fun r => r.waiting = v := by
  unfold run.Run.batch
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_hand_level_wai {x : run.Run} (h : x.waiting = v) (a1) :
    If (run.Run.hand_level x a1) fun r => r.waiting = v := by
  unfold run.Run.hand_level
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_hand_left_wai {x : run.Run} (h : x.waiting = v) (a1) :
    If (run.Run.hand_left x a1) fun r => r.waiting = v := by
  unfold run.Run.hand_left
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem hand_slots_wai {x : run.Run} (h : x.waiting = v) (i) : If (run.spread.Run.hand_slots x i) fun r => r.waiting = v :=
  (hand_slots_shape x i).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem run_Run_prepare_loop_wai {x : run.Run} (h : x.waiting = v) (a0) :
    If (run.Run.prepare_loop a0 x) fun r => r.waiting = v := by
  unfold run.Run.prepare_loop
  refine If.loop _ (fun s => s.2.waiting = v) _ (fun s h => ?_) _ h
  unfold run.Run.prepare_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_hand_level_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_hand_level_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_hand_left_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_hand_left_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact hand_slots_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (hand_slots_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_begin_ring_wai {x : run.Run} (h : x.waiting = v) (a1 a2) :
    If (run.after.Run.begin_ring x a1 a2) fun r => r.waiting = v := by
  unfold run.after.Run.begin_ring
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_begin_check_loop_wai {x : run.Run} (h : x.waiting = v) (a0 a2) :
    If (run.after.Run.begin_check_loop a0 x a2) fun r => r.waiting = v := by
  unfold run.after.Run.begin_check_loop
  refine If.loop _ (fun s => s.2.waiting = v) _ (fun s h => ?_) _ h
  unfold run.after.Run.begin_check_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_begin_ring_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_begin_ring_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_begin_check_wai {x : run.Run} (h : x.waiting = v) (a1) :
    If (run.after.Run.begin_check x a1) fun r => r.waiting = v := by
  unfold run.after.Run.begin_check
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_begin_check_loop_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_begin_check_loop_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_prepare_active_loop0_wai {x : run.Run} (h : x.waiting = v) (a0) :
    If (run.after.Run.prepare_active_loop0 a0 x) fun r => r.waiting = v := by
  unfold run.after.Run.prepare_active_loop0
  refine If.loop _ (fun s => s.2.waiting = v) _ (fun s h => ?_) _ h
  unfold run.after.Run.prepare_active_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_begin_check_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_begin_check_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_left_active_wai {x : run.Run} (h : x.waiting = v) (a1) :
    If (run.after.Run.left_active x a1) fun r => r.waiting = v := by
  unfold run.after.Run.left_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_level_active_wai {x : run.Run} (h : x.waiting = v) (a1) :
    If (run.after.Run.level_active x a1) fun r => r.waiting = v := by
  unfold run.after.Run.level_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_prepare_active_loop1_wai {x : run.Run} (h : x.waiting = v) (a0) :
    If (run.after.Run.prepare_active_loop1 a0 x) fun r => r.waiting = v := by
  unfold run.after.Run.prepare_active_loop1
  refine If.loop _ (fun s => s.2.waiting = v) _ (fun s h => ?_) _ h
  unfold run.after.Run.prepare_active_loop1.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_left_active_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_left_active_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_level_active_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_level_active_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_prepare_active_wai {x : run.Run} (h : x.waiting = v) :
    If (run.after.Run.prepare_active x) fun r => r.waiting = v := by
  unfold run.after.Run.prepare_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_prepare_active_loop0_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_prepare_active_loop0_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_prepare_active_loop1_wai (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_prepare_active_loop1_wai (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split

end Refine.Frazil.Chained
