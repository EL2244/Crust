import Refine.Frazil.Proof.Chained.Parts
/-! # The calls that keep all public vectors -/
namespace Refine.Frazil.Chained
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
variable [X : seed_engine.Ext] {T : Type} {v : alloc.vec.Vec store.Data}
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
theorem stop_firm_pub {x : run.Run} (h : x.store.publics = v) : If (run.firm.Run.stop_firm x) fun r => r.store.publics = v :=
  (stop_firm_shape x).mono fun _ ⟨_, e, _⟩ => by rw [e]; exact h
theorem prepare_firm_pub {x : run.Run} (h : x.store.publics = v) : If (run.firm.Run.prepare_firm x) fun r => r.store.publics = v :=
  (prepare_firm_shape x).mono fun _ ⟨_, _, e, _⟩ => by rw [e]; exact h
theorem room_pub {x : run.Run} (h : x.store.publics = v) : If (run.sealed.Run.room_for_lists x) fun r => r.store.publics = v :=
  (room_shape x).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem seal_pub {x : run.Run} (h : x.store.publics = v) (k o) : If (run.sealed.Run.seal x k o) fun r => r.1.store.publics = v :=
  (seal_shape x k o).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem run_Run_stop_pub {x : run.Run} (h : x.store.publics = v) :
    If (run.Run.stop x) fun r => r.store.publics = v := by
  unfold run.Run.stop
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact stop_firm_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (stop_firm_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_ends_pub {x : run.Run} (h : x.store.publics = v) (a1 : core.result.Result T Abort) :
    If (run.Run.ends x a1) fun r => r.2.store.publics = v := by
  unfold run.Run.ends
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_stop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_stop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_put_star_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.put_star a0 x a2 a3 a4) fun r => r.1.publics = v := by
  unfold terms.put_star
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_put_ring_form_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.put_ring_form a0 x a2 a3 a4) fun r => r.1.publics = v := by
  unfold terms.put_ring_form
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact terms_put_star_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_put_star_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_ring_form_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3) :
    If (terms.ring_form a0 x a2 a3) fun r => r.2.publics = v := by
  unfold terms.ring_form
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact terms_put_ring_form_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_put_ring_form_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem bundle_ring_blocks_loop_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a3 a5 a6 a7 a8 a9 a10) :
    If (bundle.ring_blocks_loop a0 a1 a2 a3 x a5 a6 a7 a8 a9 a10) fun r => r.2.1.publics = v := by
  unfold bundle.ring_blocks_loop
  refine If.loop _ (fun s => s.2.1.publics = v) _ (fun s h => ?_) _ h
  unfold bundle.ring_blocks_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact terms_ring_form_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_ring_form_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem bundle_ring_blocks_pub {x : store.Store} (h : x.publics = v) (a0 a1 a3 a4 a5) :
    If (bundle.ring_blocks a0 a1 x a3 a4 a5) fun r => r.2.1.publics = v := by
  unfold bundle.ring_blocks
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact bundle_ring_blocks_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (bundle_ring_blocks_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem bundle_ring_bundle_loop_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a3 a5 a6 a7 a8 a9 a10) :
    If (bundle.ring_bundle_loop a0 a1 a2 a3 x a5 a6 a7 a8 a9 a10) fun r => r.1.publics = v := by
  unfold bundle.ring_bundle_loop
  refine If.loop _ (fun s => s.2.1.publics = v) _ (fun s h => ?_) _ h
  unfold bundle.ring_bundle_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact bundle_ring_blocks_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (bundle_ring_blocks_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem bundle_ring_bundle_pub {x : store.Store} (h : x.publics = v) (a0 a1 a3 a4 a5) :
    If (bundle.ring_bundle a0 a1 x a3 a4 a5) fun r => r.2.publics = v := by
  unfold bundle.ring_bundle
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact bundle_ring_bundle_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (bundle_ring_bundle_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem bundle_send_these_loop0_pub {x : store.Store} (h : x.publics = v) (a0 a1 a3 a4 a5 a6 a7) :
    If (bundle.send_these_loop0 a0 a1 x a3 a4 a5 a6 a7) fun r => r.1.publics = v := by
  unfold bundle.send_these_loop0
  refine If.loop _ (fun s => s.2.1.publics = v) _ (fun s h => ?_) _ h
  unfold bundle.send_these_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact bundle_ring_bundle_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (bundle_ring_bundle_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem bundle_send_these_pub {x : store.Store} (h : x.publics = v) (a0 a1 a3 a4 a5) :
    If (bundle.send_these a0 a1 x a3 a4 a5) fun r => r.1.publics = v := by
  unfold bundle.send_these
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact bundle_send_these_loop0_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (bundle_send_these_loop0_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem bundle_send_rings_pub {x : store.Store} (h : x.publics = v) (a0 a1 a3 a4 a5) :
    If (bundle.send_rings a0 a1 x a3 a4 a5) fun r => r.1.publics = v := by
  unfold bundle.send_rings
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact bundle_send_these_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (bundle_send_these_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_term_pub {x : run.Run} (h : x.store.publics = v) (a1 a2 a3) :
    If (run.Run.term x a1 a2 a3) fun r => r.2.store.publics = v := by
  unfold run.Run.term
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact terms_ring_form_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_ring_form_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_weight_pub {x : run.Run} (h : x.store.publics = v) (a1 a2) :
    If (run.Run.weight x a1 a2) fun r => r.2.store.publics = v := by
  unfold run.Run.weight
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_first_part_pub {x : run.Run} (h : x.store.publics = v) (a1) :
    If (run.Run.first_part x a1) fun r => r.2.store.publics = v := by
  unfold run.Run.first_part
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_term_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_term_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_weight_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_weight_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_add_further_pub {x : run.Run} (h : x.store.publics = v) (a1 a2 a3) :
    If (run.Run.add_further x a1 a2 a3) fun r => r.1.store.publics = v := by
  unfold run.Run.add_further
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_weight_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_weight_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_part_loop_pub {x : run.Run} (h : x.store.publics = v) (a0 a2 a3) :
    If (run.Run.part_loop a0 x a2 a3) fun r => r.1.store.publics = v := by
  unfold run.Run.part_loop
  refine If.loop _ (fun s => s.2.1.store.publics = v) _ (fun s h => ?_) _ h
  unfold run.Run.part_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_add_further_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_add_further_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_part_pub {x : run.Run} (h : x.store.publics = v) (a1) :
    If (run.Run.part x a1) fun r => r.2.store.publics = v := by
  unfold run.Run.part
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_first_part_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_first_part_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_part_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_part_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_gather_pub {x : run.Run} (h : x.store.publics = v) (a1 a2) :
    If (run.Run.gather x a1 a2) fun r => r.2.1.store.publics = v := by
  unfold run.Run.gather
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_part_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_part_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_gather_all_loop_pub {x : run.Run} (h : x.store.publics = v) (a0 a2) :
    If (run.Run.gather_all_loop a0 x a2) fun r => r.2.1.store.publics = v := by
  unfold run.Run.gather_all_loop
  refine If.loop _ (fun s => s.2.1.store.publics = v) _ (fun s h => ?_) _ h
  unfold run.Run.gather_all_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_gather_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_gather_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_gather_all_pub {x : run.Run} (h : x.store.publics = v) (a1) :
    If (run.Run.gather_all x a1) fun r => r.2.1.store.publics = v := by
  unfold run.Run.gather_all
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_gather_all_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_gather_all_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_places_pub {x : run.Run} (h : x.store.publics = v) (a1) :
    If (run.Run.places x a1) fun r => r.2.store.publics = v := by
  unfold run.Run.places
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact room_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (room_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact bundle_send_rings_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (bundle_send_rings_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_gather_all_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_gather_all_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_keep_words_loop_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a4 a5) :
    If (draw.keep_words_loop a0 a1 a2 x a4 a5) fun r => r.publics = v := by
  unfold draw.keep_words_loop
  refine If.loop _ (fun s => s.2.2.publics = v) _ (fun s h => ?_) _ h
  unfold draw.keep_words_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_keep_words_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2) :
    If (draw.keep_words a0 a1 a2 x) fun r => r.publics = v := by
  unfold draw.keep_words
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_keep_words_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_keep_words_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_keep_residues_loop_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2) :
    If (draw.keep_residues_loop a0 a1 a2 x) fun r => r.publics = v := by
  unfold draw.keep_residues_loop
  refine If.loop _ (fun s => s.2.2.publics = v) _ (fun s h => ?_) _ h
  unfold draw.keep_residues_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_keep_residues_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2) :
    If (draw.keep_residues a0 a1 a2 x) fun r => r.publics = v := by
  unfold draw.keep_residues
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_keep_residues_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_keep_residues_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_short_finish_primes_loop1_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2) :
    If (draw.short.finish_primes_loop1 a0 a1 a2 x) fun r => r.publics = v := by
  unfold draw.short.finish_primes_loop1
  refine If.loop _ (fun s => s.2.2.publics = v) _ (fun s h => ?_) _ h
  unfold draw.short.finish_primes_loop1.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_short_finish_primes_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a3) :
    If (draw.short.finish_primes a0 a1 a2 a3 x) fun r => r.publics = v := by
  unfold draw.short.finish_primes
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_short_finish_primes_loop1_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_short_finish_primes_loop1_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_short_finish_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a3) :
    If (draw.short.finish a0 a1 a2 a3 x) fun r => r.publics = v := by
  unfold draw.short.finish
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_keep_words_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_keep_words_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact draw_keep_residues_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_keep_residues_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact draw_short_finish_primes_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_short_finish_primes_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_short_draw_loop2_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a4 a5) :
    If (draw.short.draw_loop2 a0 a1 a2 x a4 a5) fun r => r.publics = v := by
  unfold draw.short.draw_loop2
  refine If.loop _ (fun s => s.2.publics = v) _ (fun s h => ?_) _ h
  unfold draw.short.draw_loop2.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_short_finish_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_short_finish_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_short_draw_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a3 a4 a5) :
    If (draw.short.draw a0 a1 a2 a3 a4 a5 x) fun r => r.2.publics = v := by
  unfold draw.short.draw
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_short_draw_loop2_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_short_draw_loop2_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_draw_slot_loop_pub {x : store.Store} (h : x.publics = v) (b0 b1 b2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a36 a37) :
    If (draw.draw_slot_loop b0 b1 b2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 x a36 a37) fun r => r.2.publics = v := by
  unfold draw.draw_slot_loop
  refine If.loop _ (fun s => s.2.2.publics = v) _ (fun s h => ?_) _ h
  unfold draw.draw_slot_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_keep_words_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_keep_words_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact draw_keep_residues_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_keep_residues_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_draw_slot_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a3 a4 a5) :
    If (draw.draw_slot a0 a1 a2 a3 a4 a5 x) fun r => r.2.publics = v := by
  unfold draw.draw_slot
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_draw_slot_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_draw_slot_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_draw_all_loop1_pub {x : store.Store} (h : x.publics = v) (b0 b1 b2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a36 a37 a38 a39) :
    If (draw.draw_all_loop1 b0 b1 b2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 x a36 a37 a38 a39) fun r => r.1.publics = v := by
  unfold draw.draw_all_loop1
  refine If.loop _ (fun s => s.2.1.publics = v) _ (fun s h => ?_) _ h
  unfold draw.draw_all_loop1.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_draw_slot_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_draw_slot_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_large_put_pub {x : store.Store} (h : x.publics = v) (a0 a1) :
    If (draw.large.put a0 a1 x) fun r => r.publics = v := by
  unfold draw.large.put
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_large_draw_loop1_pub {x : store.Store} (h : x.publics = v) (b0 b1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19) :
    If (draw.large.draw_loop1 b0 b1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 x) fun r => r.publics = v := by
  unfold draw.large.draw_loop1
  refine If.loop _ (fun s => s.2.publics = v) _ (fun s h => ?_) _ h
  unfold draw.large.draw_loop1.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_large_put_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_large_put_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_large_draw_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a3 a4) :
    If (draw.large.draw a0 a1 a2 a3 a4 x) fun r => r.2.publics = v := by
  unfold draw.large.draw
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_large_draw_loop1_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_large_draw_loop1_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_numbers_keep_numbers_loop_pub {x : store.Store} (h : x.publics = v) (a0 a1) :
    If (draw.numbers.keep_numbers_loop a0 a1 x) fun r => r.publics = v := by
  unfold draw.numbers.keep_numbers_loop
  refine If.loop _ (fun s => s.2.publics = v) _ (fun s h => ?_) _ h
  unfold draw.numbers.keep_numbers_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_numbers_keep_numbers_pub {x : store.Store} (h : x.publics = v) (a0 a1) :
    If (draw.numbers.keep_numbers a0 a1 x) fun r => r.publics = v := by
  unfold draw.numbers.keep_numbers
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_numbers_keep_numbers_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_numbers_keep_numbers_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_numbers_keep_rings_loop_pub {x : store.Store} (h : x.publics = v) (a0 a1) :
    If (draw.numbers.keep_rings_loop a0 a1 x) fun r => r.publics = v := by
  unfold draw.numbers.keep_rings_loop
  refine If.loop _ (fun s => s.2.publics = v) _ (fun s h => ?_) _ h
  unfold draw.numbers.keep_rings_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_numbers_keep_numbers_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_numbers_keep_numbers_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_numbers_keep_rings_pub {x : store.Store} (h : x.publics = v) (a0 a1) :
    If (draw.numbers.keep_rings a0 a1 x) fun r => r.publics = v := by
  unfold draw.numbers.keep_rings
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_numbers_keep_rings_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_numbers_keep_rings_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_numbers_keep_primes_loop_pub {x : store.Store} (h : x.publics = v) (a0 a1) :
    If (draw.numbers.keep_primes_loop a0 a1 x) fun r => r.publics = v := by
  unfold draw.numbers.keep_primes_loop
  refine If.loop _ (fun s => s.2.publics = v) _ (fun s h => ?_) _ h
  unfold draw.numbers.keep_primes_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_numbers_keep_primes_pub {x : store.Store} (h : x.publics = v) (a0 a1) :
    If (draw.numbers.keep_primes a0 a1 x) fun r => r.publics = v := by
  unfold draw.numbers.keep_primes
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_numbers_keep_primes_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_numbers_keep_primes_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_numbers_keep_small_loop_pub {x : store.Store} (h : x.publics = v) (a0) :
    If (draw.numbers.keep_small_loop a0 x) fun r => r.publics = v := by
  unfold draw.numbers.keep_small_loop
  refine If.loop _ (fun s => s.2.publics = v) _ (fun s h => ?_) _ h
  unfold draw.numbers.keep_small_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_numbers_keep_small_pub {x : store.Store} (h : x.publics = v) (a0) :
    If (draw.numbers.keep_small a0 x) fun r => r.publics = v := by
  unfold draw.numbers.keep_small
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_numbers_keep_small_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_numbers_keep_small_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_numbers_draw_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a3 a4) :
    If (draw.numbers.draw a0 a1 a2 a3 a4 x) fun r => r.2.publics = v := by
  unfold draw.numbers.draw
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_numbers_keep_rings_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_numbers_keep_rings_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact draw_numbers_keep_primes_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_numbers_keep_primes_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact draw_numbers_keep_small_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_numbers_keep_small_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_draw_all_loop2_pub {x : store.Store} (h : x.publics = v) (b0 b1 b2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a36 a37 a38 a39) :
    If (draw.draw_all_loop2 b0 b1 b2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 x a36 a37 a38 a39) fun r => r.publics = v := by
  unfold draw.draw_all_loop2
  refine If.loop _ (fun s => s.2.1.publics = v) _ (fun s h => ?_) _ h
  unfold draw.draw_all_loop2.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_large_draw_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_large_draw_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact draw_numbers_draw_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_numbers_draw_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_draw_all_loop4_pub {x : store.Store} (h : x.publics = v) (b0 b1 b2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a36 a37 a38 a39) :
    If (draw.draw_all_loop4 b0 b1 b2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 x a36 a37 a38 a39) fun r => r.1.publics = v := by
  unfold draw.draw_all_loop4
  refine If.loop _ (fun s => s.2.1.publics = v) _ (fun s h => ?_) _ h
  unfold draw.draw_all_loop4.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_draw_slot_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_draw_slot_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_draw_all_loop5_pub {x : store.Store} (h : x.publics = v) (b0 b1 b2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a36 a37 a38 a39) :
    If (draw.draw_all_loop5 b0 b1 b2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 x a36 a37 a38 a39) fun r => r.publics = v := by
  unfold draw.draw_all_loop5
  refine If.loop _ (fun s => s.2.1.publics = v) _ (fun s h => ?_) _ h
  unfold draw.draw_all_loop5.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_large_draw_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_large_draw_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact draw_numbers_draw_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_numbers_draw_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_draw_all_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a3 a4) :
    If (draw.draw_all a0 a1 a2 a3 a4 x) fun r => r.publics = v := by
  unfold draw.draw_all
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_short_draw_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_short_draw_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact draw_draw_all_loop1_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_draw_all_loop1_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact draw_draw_all_loop2_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_draw_all_loop2_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact draw_draw_all_loop4_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_draw_all_loop4_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact draw_draw_all_loop5_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_draw_all_loop5_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_draw_among_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a3 a4) :
    If (draw.draw_among a0 a1 a2 a3 a4 x) fun r => r.publics = v := by
  unfold draw.draw_among
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_draw_all_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_draw_all_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_judge_loop_pub {x : store.Store} (h : x.publics = v) (a0) :
    If (run.after.Run.judge_loop a0 x) fun r => r.publics = v := by
  unfold run.after.Run.judge_loop
  refine If.loop _ (fun s => s.2.publics = v) _ (fun s h => ?_) _ h
  unfold run.after.Run.judge_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_judge_pub {x : run.Run} (h : x.store.publics = v) (a1 a2 a3) :
    If (run.after.Run.judge x a1 a2 a3) fun r => r.1.store.publics = v := by
  unfold run.after.Run.judge
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_draw_among_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_draw_among_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_weight_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_weight_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_judge_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_judge_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_round_pub {x : run.Run} (h : x.store.publics = v) (a1) :
    If (run.after.Run.round x a1) fun r => r.2.store.publics = v := by
  unfold run.after.Run.round
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact seal_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (seal_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_places_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_places_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_judge_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_judge_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem draw_draw_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a3) :
    If (draw.draw a0 a1 a2 a3 x) fun r => r.publics = v := by
  unfold draw.draw
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_draw_among_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_draw_among_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_all_tested_pub {x : run.Run} (h : x.store.publics = v) (a1) :
    If (run.Run.all_tested x a1) fun r => r.2.store.publics = v := by
  unfold run.Run.all_tested
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_draw_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_draw_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_verdict_pub {x : run.Run} (h : x.store.publics = v) (a1) :
    If (run.Run.verdict x a1) fun r => r.2.store.publics = v := by
  unfold run.Run.verdict
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_weight_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_weight_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_all_tested_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_all_tested_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_next_pub {x : run.Run} (h : x.store.publics = v) (a1) :
    If (run.Run.next x a1) fun r => r.2.store.publics = v := by
  unfold run.Run.next
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_round_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_round_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_verdict_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_verdict_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_begin_ring_pub {x : run.Run} (h : x.store.publics = v) (a1 a2) :
    If (run.after.Run.begin_ring x a1 a2) fun r => r.store.publics = v := by
  unfold run.after.Run.begin_ring
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_begin_check_loop_pub {x : run.Run} (h : x.store.publics = v) (a0 a2) :
    If (run.after.Run.begin_check_loop a0 x a2) fun r => r.store.publics = v := by
  unfold run.after.Run.begin_check_loop
  refine If.loop _ (fun s => s.2.store.publics = v) _ (fun s h => ?_) _ h
  unfold run.after.Run.begin_check_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_begin_ring_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_begin_ring_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_begin_check_pub {x : run.Run} (h : x.store.publics = v) (a1) :
    If (run.after.Run.begin_check x a1) fun r => r.store.publics = v := by
  unfold run.after.Run.begin_check
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_begin_check_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_begin_check_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_prepare_active_loop0_pub {x : run.Run} (h : x.store.publics = v) (a0) :
    If (run.after.Run.prepare_active_loop0 a0 x) fun r => r.store.publics = v := by
  unfold run.after.Run.prepare_active_loop0
  refine If.loop _ (fun s => s.2.store.publics = v) _ (fun s h => ?_) _ h
  unfold run.after.Run.prepare_active_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_begin_check_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_begin_check_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_left_active_pub {x : run.Run} (h : x.store.publics = v) (a1) :
    If (run.after.Run.left_active x a1) fun r => r.store.publics = v := by
  unfold run.after.Run.left_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_level_active_pub {x : run.Run} (h : x.store.publics = v) (a1) :
    If (run.after.Run.level_active x a1) fun r => r.store.publics = v := by
  unfold run.after.Run.level_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_prepare_active_loop1_pub {x : run.Run} (h : x.store.publics = v) (a0) :
    If (run.after.Run.prepare_active_loop1 a0 x) fun r => r.store.publics = v := by
  unfold run.after.Run.prepare_active_loop1
  refine If.loop _ (fun s => s.2.store.publics = v) _ (fun s h => ?_) _ h
  unfold run.after.Run.prepare_active_loop1.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_left_active_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_left_active_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_level_active_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_level_active_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_prepare_active_pub {x : run.Run} (h : x.store.publics = v) :
    If (run.after.Run.prepare_active x) fun r => r.store.publics = v := by
  unfold run.after.Run.prepare_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_after_Run_prepare_active_loop0_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_prepare_active_loop0_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_prepare_active_loop1_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_prepare_active_loop1_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop0_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.form_loop0 a0 x a2 a3 a4) fun r => r.1.publics = v := by
  unfold terms.form_loop0
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop1_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.form_loop1 a0 x a2 a3 a4) fun r => r.1.publics = v := by
  unfold terms.form_loop1
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop1.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop2_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.form_loop2 a0 x a2 a3 a4) fun r => r.1.publics = v := by
  unfold terms.form_loop2
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop2.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop3_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.form_loop3 a0 x a2 a3 a4) fun r => r.1.publics = v := by
  unfold terms.form_loop3
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop3.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop4_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.form_loop4 a0 x a2 a3 a4) fun r => r.1.publics = v := by
  unfold terms.form_loop4
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop4.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop6_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4 a5) :
    If (terms.form_loop6 a0 x a2 a3 a4 a5) fun r => r.1.publics = v := by
  unfold terms.form_loop6
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop6.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop7_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.form_loop7 a0 x a2 a3 a4) fun r => r.1.publics = v := by
  unfold terms.form_loop7
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop7.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop8_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.form_loop8 a0 x a2 a3 a4) fun r => r.1.publics = v := by
  unfold terms.form_loop8
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop8.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop9_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.form_loop9 a0 x a2 a3 a4) fun r => r.1.publics = v := by
  unfold terms.form_loop9
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop9.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop10_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.form_loop10 a0 x a2 a3 a4) fun r => r.1.publics = v := by
  unfold terms.form_loop10
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop10.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop11_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.form_loop11 a0 x a2 a3 a4) fun r => r.1.publics = v := by
  unfold terms.form_loop11
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop11.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop12_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.form_loop12 a0 x a2 a3 a4) fun r => r.1.publics = v := by
  unfold terms.form_loop12
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop12.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop13_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.form_loop13 a0 x a2 a3 a4) fun r => r.1.publics = v := by
  unfold terms.form_loop13
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop13.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_loop14_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.form_loop14 a0 x a2 a3 a4) fun r => r.1.publics = v := by
  unfold terms.form_loop14
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold terms.form_loop14.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem terms_form_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (terms.form a0 x a2 a3 a4) fun r => r.2.publics = v := by
  unfold terms.form
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact terms_form_loop0_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop0_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop1_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop1_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop2_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop2_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop3_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop3_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop4_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop4_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop6_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop6_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop7_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop7_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop8_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop8_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop9_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop9_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop10_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop10_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop11_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop11_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop12_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop12_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop13_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop13_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact terms_form_loop14_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_loop14_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_form_loop_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a3 a5 a6) :
    If (run.Run.form_loop a0 a1 a2 a3 x a5 a6) fun r => r.1.publics = v := by
  unfold run.Run.form_loop
  refine If.loop _ (fun s => s.2.1.publics = v) _ (fun s h => ?_) _ h
  unfold run.Run.form_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact terms_form_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (terms_form_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_form_pub {x : run.Run} (h : x.store.publics = v) :
    If (run.Run.form x) fun r => r.2.store.publics = v := by
  unfold run.Run.form
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_form_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_form_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem link_State_sums_loop0_loop0_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a4 a5 a6 a7 a8 a9 a10 a11 a12) :
    If (link.State.sums_loop0_loop0 a0 a1 a2 x a4 a5 a6 a7 a8 a9 a10 a11 a12) fun r => r.publics = v := by
  unfold link.State.sums_loop0_loop0
  refine If.loop _ (fun s => s.2.publics = v) _ (fun s h => ?_) _ h
  unfold link.State.sums_loop0_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem link_State_sums_loop0_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a3 a5) :
    If (link.State.sums_loop0 a0 a1 a2 a3 x a5) fun r => r.publics = v := by
  unfold link.State.sums_loop0
  refine If.loop _ (fun s => s.2.publics = v) _ (fun s h => ?_) _ h
  unfold link.State.sums_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact link_State_sums_loop0_loop0_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (link_State_sums_loop0_loop0_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem link_State_sums_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2) :
    If (link.State.sums a0 a1 a2 x) fun r => r.2.2.publics = v := by
  unfold link.State.sums
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact link_State_sums_loop0_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (link_State_sums_loop0_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem link_State_prove_loop0_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a3 a4 a6 a7) :
    If (link.State.prove_loop0 a0 a1 a2 a3 a4 x a6 a7) fun r => r.1.publics = v := by
  unfold link.State.prove_loop0
  refine If.loop _ (fun s => s.2.2.1.publics = v) _ (fun s h => ?_) _ h
  unfold link.State.prove_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem link_State_prove_pub {x : store.Store} (h : x.publics = v) (a0 a1 a2 a3 a4) :
    If (link.State.prove a0 a1 a2 a3 a4 x) fun r => r.2.publics = v := by
  unfold link.State.prove
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact link_State_prove_loop0_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (link_State_prove_loop0_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem link_State_rows_loop0_pub {x : store.Store} (h : x.publics = v) (b0 b1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a25 a26 a27 a28 a29) :
    If (link.State.rows_loop0 b0 b1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 x a25 a26 a27 a28 a29) fun r => r.1.publics = v := by
  unfold link.State.rows_loop0
  refine If.loop _ (fun s => s.2.1.publics = v) _ (fun s h => ?_) _ h
  unfold link.State.rows_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem link_State_rows_loop1_pub {x : store.Store} (h : x.publics = v) (b0 b1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a25 a26 a27 a28 a29 a30 a31) :
    If (link.State.rows_loop1 b0 b1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 x a25 a26 a27 a28 a29 a30 a31) fun r => r.publics = v := by
  unfold link.State.rows_loop1
  refine If.loop _ (fun s => s.2.1.publics = v) _ (fun s h => ?_) _ h
  unfold link.State.rows_loop1.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem link_State_rows_pub {x : store.Store} (h : x.publics = v) (a0 a1) :
    If (link.State.rows a0 a1 x) fun r => r.2.publics = v := by
  unfold link.State.rows
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact link_State_rows_loop0_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (link_State_rows_loop0_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact link_State_rows_loop1_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (link_State_rows_loop1_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_step_link_pub {x : run.Run} (h : x.store.publics = v) :
    If (run.Run.step_link x) fun r => r.2.store.publics = v := by
  unfold run.Run.step_link
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact link_State_sums_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (link_State_sums_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact link_State_prove_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (link_State_prove_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact link_State_rows_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (link_State_rows_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_batch_pub {x : run.Run} (h : x.store.publics = v) :
    If (run.Run.batch x) fun r => r.store.publics = v := by
  unfold run.Run.batch
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_hand_level_pub {x : run.Run} (h : x.store.publics = v) (a1) :
    If (run.Run.hand_level x a1) fun r => r.store.publics = v := by
  unfold run.Run.hand_level
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_hand_left_pub {x : run.Run} (h : x.store.publics = v) (a1) :
    If (run.Run.hand_left x a1) fun r => r.store.publics = v := by
  unfold run.Run.hand_left
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem hand_slots_pub {x : run.Run} (h : x.store.publics = v) (i) : If (run.spread.Run.hand_slots x i) fun r => r.store.publics = v :=
  (hand_slots_shape x i).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem run_Run_prepare_loop_pub {x : run.Run} (h : x.store.publics = v) (a0) :
    If (run.Run.prepare_loop a0 x) fun r => r.store.publics = v := by
  unfold run.Run.prepare_loop
  refine If.loop _ (fun s => s.2.store.publics = v) _ (fun s h => ?_) _ h
  unfold run.Run.prepare_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_hand_level_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_hand_level_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_hand_left_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_hand_left_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact hand_slots_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (hand_slots_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_prepare_pub {x : run.Run} (h : x.store.publics = v) :
    If (run.Run.prepare x) fun r => r.2.store.publics = v := by
  unfold run.Run.prepare
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact prepare_firm_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (prepare_firm_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_after_Run_prepare_active_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_after_Run_prepare_active_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_form_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_form_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_step_link_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_step_link_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_batch_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_batch_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_prepare_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_prepare_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_prepared_pub {x : run.Run} (h : x.store.publics = v) (a1) :
    If (run.Run.prepared x a1) fun r => r.2.store.publics = v := by
  unfold run.Run.prepared
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_prepare_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_prepare_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_message_loop_pub {x : store.Store} (h : x.publics = v) (a0 a1 a3) :
    If (run.Run.message_loop a0 a1 x a3) fun r => r.publics = v := by
  unfold run.Run.message_loop
  refine If.loop _ (fun s => s.2.publics = v) _ (fun s h => ?_) _ h
  unfold run.Run.message_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_message_pub {x : run.Run} (h : x.store.publics = v) (a1) :
    If (run.Run.message x a1) fun r => r.2.store.publics = v := by
  unfold run.Run.message
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_next_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_next_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_prepared_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_prepared_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_message_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_message_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_send_pub {x : run.Run} (h : x.store.publics = v) (f : x.firm = none) (a1) :
    If (run.Run.send x a1) fun r => r.2.store.publics = v := by
  unfold run.Run.send
  refine If.plain f ?_
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_ends_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_ends_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_message_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_message_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_finish_loop_pub {x : store.Store} (h : x.publics = v) (a0) :
    If (run.Run.finish_loop a0 x) fun r => r.publics = v := by
  unfold run.Run.finish_loop
  refine If.loop _ (fun s => s.2.publics = v) _ (fun s h => ?_) _ h
  unfold run.Run.finish_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_finish_pub {x : run.Run} (h : x.store.publics = v) (f : x.firm = none) (a1) :
    If (run.Run.finish x a1) fun r => r.2.store.publics = v := by
  unfold run.Run.finish
  refine If.plain f ?_
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact run_Run_ends_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_ends_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact run_Run_finish_loop_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (run_Run_finish_loop_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem link_State_start_loop0_loop0_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3) :
    If (link.State.start_loop0_loop0 a0 x a2 a3) fun r => r.publics = v := by
  unfold link.State.start_loop0_loop0
  refine If.loop _ (fun s => s.2.publics = v) _ (fun s h => ?_) _ h
  unfold link.State.start_loop0_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem link_State_start_loop0_pub {x : store.Store} (h : x.publics = v) (a0 a1 a3) :
    If (link.State.start_loop0 a0 a1 x a3) fun r => r.publics = v := by
  unfold link.State.start_loop0
  refine If.loop _ (fun s => s.2.publics = v) _ (fun s h => ?_) _ h
  unfold link.State.start_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact link_State_start_loop0_loop0_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (link_State_start_loop0_loop0_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem link_State_start_pub {x : store.Store} (h : x.publics = v) (a0 a1 a3) :
    If (link.State.start a0 a1 x a3) fun r => r.2.publics = v := by
  unfold link.State.start
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact link_State_start_loop0_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (link_State_start_loop0_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_joined_pub {x : run.Run} (h : x.store.publics = v) (a1 a2) :
    If (run.Run.joined x a1 a2) fun r => r.2.store.publics = v := by
  unfold run.Run.joined
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact draw_draw_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (draw_draw_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | with_reducible exact link_State_start_pub (by with_unfolding_all assumption) .. | with_reducible refine If.next (link_State_start_pub (by with_unfolding_all assumption) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_judged_pub {x : run.Run} (h : x.store.publics = v) (a1 a2) :
    If (run.after.Run.judged x a1 a2) fun r => r.2.store.publics = v := by
  unfold run.after.Run.judged
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_after_Run_fold_active_pub {x : run.Run} (h : x.store.publics = v) (a1 a2) :
    If (run.after.Run.fold_active x a1 a2) fun r => r.2.1.store.publics = v := by
  unfold run.after.Run.fold_active
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem run_Run_take_place_loop_pub {x : store.Store} (h : x.publics = v) (a0 a2 a3 a4) :
    If (run.Run.take_place_loop a0 x a2 a3 a4) fun r => r.publics = v := by
  unfold run.Run.take_place_loop
  refine If.loop _ (fun s => s.2.publics = v) _ (fun s h => ?_) _ h
  unfold run.Run.take_place_loop.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_ | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split

end Refine.Frazil.Chained
