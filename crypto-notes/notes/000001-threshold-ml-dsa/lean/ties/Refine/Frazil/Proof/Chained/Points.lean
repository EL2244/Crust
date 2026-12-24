import Refine.Frazil.Proof.Chained.Parts
/-! # The calls that keep all points -/
namespace Refine.Frazil.Chained
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
variable [X : seed_engine.Ext] {T : Type} {v : alloc.vec.Vec store.Data}
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
theorem stop_firm_pts {x : run.Run} (h : x.store.points = v) : If (run.firm.Run.stop_firm x) fun r => r.store.points = v :=
  (stop_firm_shape x).mono fun _ ⟨_, e, _⟩ => by rw [e]; exact h
theorem prepare_firm_pts {x : run.Run} (h : x.store.points = v) : If (run.firm.Run.prepare_firm x) fun r => r.store.points = v :=
  (prepare_firm_shape x).mono fun _ ⟨_, _, e, _⟩ => by rw [e]; exact h
theorem room_pts {x : run.Run} (h : x.store.points = v) : If (run.sealed.Run.room_for_lists x) fun r => r.store.points = v :=
  (room_shape x).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem seal_pts {x : run.Run} (h : x.store.points = v) (k o) : If (run.sealed.Run.seal x k o) fun r => r.1.store.points = v :=
  (seal_shape x k o).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem terms_put_star_pts {x : store.Store} (h : x.points = v) (a0 a2 a3 a4) :
    If (terms.put_star a0 x a2 a3 a4) fun r => r.1.points = v := by
  unfold terms.put_star
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_put_ring_form_pts {x : store.Store} (h : x.points = v) (a0 a2 a3 a4) :
    If (terms.put_ring_form a0 x a2 a3 a4) fun r => r.1.points = v := by
  unfold terms.put_ring_form
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact terms_put_star_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_put_star_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_ring_form_pts {x : store.Store} (h : x.points = v) (a0 a2 a3) :
    If (terms.ring_form a0 x a2 a3) fun r => r.2.points = v := by
  unfold terms.ring_form
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact terms_put_ring_form_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_put_ring_form_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem bundle_ring_blocks_loop_pts {x : store.Store} (h : x.points = v) (a0 a1 a2 a3 a5 a6 a7 a8 a9 a10) :
    If (bundle.ring_blocks_loop a0 a1 a2 a3 x a5 a6 a7 a8 a9 a10) fun r => r.2.1.points = v := by
  unfold bundle.ring_blocks_loop
  refine If.loop _ (fun s => s.2.1.points = v) _ (fun s h => ?_) _ h
  unfold bundle.ring_blocks_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact terms_ring_form_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_ring_form_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem bundle_ring_blocks_pts {x : store.Store} (h : x.points = v) (a0 a1 a3 a4 a5) :
    If (bundle.ring_blocks a0 a1 x a3 a4 a5) fun r => r.2.1.points = v := by
  unfold bundle.ring_blocks
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact bundle_ring_blocks_loop_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (bundle_ring_blocks_loop_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem bundle_ring_bundle_loop_pts {x : store.Store} (h : x.points = v) (a0 a1 a2 a3 a5 a6 a7 a8 a9 a10) :
    If (bundle.ring_bundle_loop a0 a1 a2 a3 x a5 a6 a7 a8 a9 a10) fun r => r.1.points = v := by
  unfold bundle.ring_bundle_loop
  refine If.loop _ (fun s => s.2.1.points = v) _ (fun s h => ?_) _ h
  unfold bundle.ring_bundle_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact bundle_ring_blocks_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (bundle_ring_blocks_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem bundle_ring_bundle_pts {x : store.Store} (h : x.points = v) (a0 a1 a3 a4 a5) :
    If (bundle.ring_bundle a0 a1 x a3 a4 a5) fun r => r.2.points = v := by
  unfold bundle.ring_bundle
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact bundle_ring_bundle_loop_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (bundle_ring_bundle_loop_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem bundle_send_these_loop0_pts {x : store.Store} (h : x.points = v) (a0 a1 a3 a4 a5 a6 a7) :
    If (bundle.send_these_loop0 a0 a1 x a3 a4 a5 a6 a7) fun r => r.1.points = v := by
  unfold bundle.send_these_loop0
  refine If.loop _ (fun s => s.2.1.points = v) _ (fun s h => ?_) _ h
  unfold bundle.send_these_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact bundle_ring_bundle_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (bundle_ring_bundle_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem bundle_send_these_pts {x : store.Store} (h : x.points = v) (a0 a1 a3 a4 a5) :
    If (bundle.send_these a0 a1 x a3 a4 a5) fun r => r.1.points = v := by
  unfold bundle.send_these
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact bundle_send_these_loop0_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (bundle_send_these_loop0_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem bundle_send_rings_pts {x : store.Store} (h : x.points = v) (a0 a1 a3 a4 a5) :
    If (bundle.send_rings a0 a1 x a3 a4 a5) fun r => r.1.points = v := by
  unfold bundle.send_rings
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact bundle_send_these_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (bundle_send_these_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_term_pts {x : run.Run} (h : x.store.points = v) (a1 a2 a3) :
    If (run.Run.term x a1 a2 a3) fun r => r.2.store.points = v := by
  unfold run.Run.term
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact terms_ring_form_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_ring_form_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_weight_pts {x : run.Run} (h : x.store.points = v) (a1 a2) :
    If (run.Run.weight x a1 a2) fun r => r.2.store.points = v := by
  unfold run.Run.weight
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_first_part_pts {x : run.Run} (h : x.store.points = v) (a1) :
    If (run.Run.first_part x a1) fun r => r.2.store.points = v := by
  unfold run.Run.first_part
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_term_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_term_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_weight_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_weight_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_add_further_pts {x : run.Run} (h : x.store.points = v) (a1 a2 a3) :
    If (run.Run.add_further x a1 a2 a3) fun r => r.1.store.points = v := by
  unfold run.Run.add_further
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_weight_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_weight_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_part_loop_pts {x : run.Run} (h : x.store.points = v) (a0 a2 a3) :
    If (run.Run.part_loop a0 x a2 a3) fun r => r.1.store.points = v := by
  unfold run.Run.part_loop
  refine If.loop _ (fun s => s.2.1.store.points = v) _ (fun s h => ?_) _ h
  unfold run.Run.part_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_add_further_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_add_further_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_part_pts {x : run.Run} (h : x.store.points = v) (a1) :
    If (run.Run.part x a1) fun r => r.2.store.points = v := by
  unfold run.Run.part
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_first_part_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_first_part_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_part_loop_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_part_loop_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_gather_pts {x : run.Run} (h : x.store.points = v) (a1 a2) :
    If (run.Run.gather x a1 a2) fun r => r.2.1.store.points = v := by
  unfold run.Run.gather
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_part_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_part_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_gather_all_loop_pts {x : run.Run} (h : x.store.points = v) (a0 a2) :
    If (run.Run.gather_all_loop a0 x a2) fun r => r.2.1.store.points = v := by
  unfold run.Run.gather_all_loop
  refine If.loop _ (fun s => s.2.1.store.points = v) _ (fun s h => ?_) _ h
  unfold run.Run.gather_all_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_gather_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_gather_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_gather_all_pts {x : run.Run} (h : x.store.points = v) (a1) :
    If (run.Run.gather_all x a1) fun r => r.2.1.store.points = v := by
  unfold run.Run.gather_all
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_gather_all_loop_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_gather_all_loop_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_places_pts {x : run.Run} (h : x.store.points = v) (a1) :
    If (run.Run.places x a1) fun r => r.2.store.points = v := by
  unfold run.Run.places
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact room_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (room_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact bundle_send_rings_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (bundle_send_rings_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_gather_all_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_gather_all_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_batch_pts {x : run.Run} (h : x.store.points = v) :
    If (run.Run.batch x) fun r => r.store.points = v := by
  unfold run.Run.batch
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_hand_level_pts {x : run.Run} (h : x.store.points = v) (a1) :
    If (run.Run.hand_level x a1) fun r => r.store.points = v := by
  unfold run.Run.hand_level
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_hand_left_pts {x : run.Run} (h : x.store.points = v) (a1) :
    If (run.Run.hand_left x a1) fun r => r.store.points = v := by
  unfold run.Run.hand_left
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem hand_slots_pts {x : run.Run} (h : x.store.points = v) (i) : If (run.spread.Run.hand_slots x i) fun r => r.store.points = v :=
  (hand_slots_shape x i).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem run_Run_prepare_loop_pts {x : run.Run} (h : x.store.points = v) (a0) :
    If (run.Run.prepare_loop a0 x) fun r => r.store.points = v := by
  unfold run.Run.prepare_loop
  refine If.loop _ (fun s => s.2.store.points = v) _ (fun s h => ?_) _ h
  unfold run.Run.prepare_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_hand_level_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_hand_level_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_hand_left_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_hand_left_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact hand_slots_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (hand_slots_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_begin_ring_pts {x : run.Run} (h : x.store.points = v) (a1 a2) :
    If (run.after.Run.begin_ring x a1 a2) fun r => r.store.points = v := by
  unfold run.after.Run.begin_ring
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_begin_check_loop_pts {x : run.Run} (h : x.store.points = v) (a0 a2) :
    If (run.after.Run.begin_check_loop a0 x a2) fun r => r.store.points = v := by
  unfold run.after.Run.begin_check_loop
  refine If.loop _ (fun s => s.2.store.points = v) _ (fun s h => ?_) _ h
  unfold run.after.Run.begin_check_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_begin_ring_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_begin_ring_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_begin_check_pts {x : run.Run} (h : x.store.points = v) (a1) :
    If (run.after.Run.begin_check x a1) fun r => r.store.points = v := by
  unfold run.after.Run.begin_check
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_begin_check_loop_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_begin_check_loop_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_prepare_active_loop0_pts {x : run.Run} (h : x.store.points = v) (a0) :
    If (run.after.Run.prepare_active_loop0 a0 x) fun r => r.store.points = v := by
  unfold run.after.Run.prepare_active_loop0
  refine If.loop _ (fun s => s.2.store.points = v) _ (fun s h => ?_) _ h
  unfold run.after.Run.prepare_active_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_begin_check_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_begin_check_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_left_active_pts {x : run.Run} (h : x.store.points = v) (a1) :
    If (run.after.Run.left_active x a1) fun r => r.store.points = v := by
  unfold run.after.Run.left_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_level_active_pts {x : run.Run} (h : x.store.points = v) (a1) :
    If (run.after.Run.level_active x a1) fun r => r.store.points = v := by
  unfold run.after.Run.level_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_prepare_active_loop1_pts {x : run.Run} (h : x.store.points = v) (a0) :
    If (run.after.Run.prepare_active_loop1 a0 x) fun r => r.store.points = v := by
  unfold run.after.Run.prepare_active_loop1
  refine If.loop _ (fun s => s.2.store.points = v) _ (fun s h => ?_) _ h
  unfold run.after.Run.prepare_active_loop1.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_left_active_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_left_active_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_level_active_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_level_active_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_prepare_active_pts {x : run.Run} (h : x.store.points = v) :
    If (run.after.Run.prepare_active x) fun r => r.store.points = v := by
  unfold run.after.Run.prepare_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_prepare_active_loop0_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_prepare_active_loop0_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_prepare_active_loop1_pts (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_prepare_active_loop1_pts (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_judged_pts {x : run.Run} (h : x.store.points = v) (a1 a2) :
    If (run.after.Run.judged x a1 a2) fun r => r.2.store.points = v := by
  unfold run.after.Run.judged
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_fold_active_pts {x : run.Run} (h : x.store.points = v) (a1 a2) :
    If (run.after.Run.fold_active x a1 a2) fun r => r.2.1.store.points = v := by
  unfold run.after.Run.fold_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split

end Refine.Frazil.Chained
