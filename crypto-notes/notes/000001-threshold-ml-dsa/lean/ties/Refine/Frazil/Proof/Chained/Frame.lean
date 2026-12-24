import Refine.Frazil.Proof.Chained.Parts
/-! # What the steps of a run leave alone -/
namespace Refine.Frazil.Chained
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open seed_engine.run (Run)
variable [X : seed_engine.Ext] {a x : Run}

/-- The plan, the name, the holder, its field and the round stay, and a run that is not firm stays so. -/
def Stays (a x : Run) : Prop := x.plan = a.plan ∧ x.rid = a.rid ∧ x.me = a.me ∧ x.small = a.small ∧ x.done = a.done ∧ (a.firm = none → x.firm = none)
set_option linter.unusedSectionVars false
theorem stop_firm_stays (h : Stays a x) : If (run.firm.Run.stop_firm x) fun r => Stays a r :=
  (stop_firm_shape x).mono fun _ ⟨_, e, f⟩ => by rw [e]; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun c => f (h.2.2.2.2.2 c)⟩
theorem prepare_firm_stays (h : Stays a x) : If (run.firm.Run.prepare_firm x) fun r => Stays a r :=
  (prepare_firm_shape x).mono fun _ ⟨_, _, e, f⟩ => by rw [e]; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun c => f (h.2.2.2.2.2 c)⟩
theorem room_stays (h : Stays a x) : If (run.sealed.Run.room_for_lists x) fun r => Stays a r :=
  (room_shape x).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem seal_stays (h : Stays a x) (k o) : If (run.sealed.Run.seal x k o) fun r => Stays a r.1 :=
  (seal_shape x k o).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem stop_stays (h : Stays a x)  : If (run.Run.stop x ) fun r => Stays a r := by
  unfold run.Run.stop
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact stop_firm_stays (by assumption) .. | refine If.next (stop_firm_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem weight_plan (it p i v u s) : If (run.Run.weight_loop it p i v u s) fun r => r.2.1 = p := by
  unfold run.Run.weight_loop
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold run.Run.weight_loop.body
  repeat' first | exact If.done rfl | exact If.done trivial | (refine If.pair fun _ _ e => ?_; cases e) | refine If.skip fun _ => ?_ | split | dsimp only
theorem weight_stays (h : Stays a x) (u s) : If (run.Run.weight x u s) fun r => Stays a r.2 := by
  unfold run.Run.weight
  refine If.next (weight_plan ..) ?_
  rintro ⟨_, _, _⟩ rfl
  exact If.done h
theorem term_stays (h : Stays a x) (p d w) : If (run.Run.term x p d w) fun r => Stays a r.2 := by
  unfold run.Run.term
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem first_part_stays (h : Stays a x) (p) : If (run.Run.first_part x p) fun r => Stays a r.2 := by
  unfold run.Run.first_part
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact weight_stays (by assumption) .. | refine If.next (weight_stays (by assumption) ..) fun _ _ => ?_
    | exact term_stays (by assumption) .. | refine If.next (term_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem add_further_stays (h : Stays a x) (p k o) : If (run.Run.add_further x p k o) fun r => Stays a r.1 := by
  unfold run.Run.add_further
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact weight_stays (by assumption) .. | refine If.next (weight_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem part_loop_stays (h : Stays a x) (it p o) : If (run.Run.part_loop it x p o) fun r => Stays a r.1 := by
  unfold run.Run.part_loop
  refine If.loop _ (fun s => Stays a s.2.1) _ (fun s h => ?_) _ h
  unfold run.Run.part_loop.body
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact add_further_stays (by assumption) .. | refine If.next (add_further_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem part_stays (h : Stays a x) (p) : If (run.Run.part x p) fun r => Stays a r.2 := by
  unfold run.Run.part
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact first_part_stays (by assumption) .. | refine If.next (first_part_stays (by assumption) ..) fun _ _ => ?_
    | exact part_loop_stays (by assumption) .. | refine If.next (part_loop_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem gather_stays (h : Stays a x) (p m) : If (run.Run.gather x p m) fun r => Stays a r.2.1 := by
  unfold run.Run.gather
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact part_stays (by assumption) .. | refine If.next (part_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem gather_loop_stays (h : Stays a x) (it m) : If (run.Run.gather_all_loop it x m) fun r => Stays a r.2.1 := by
  unfold run.Run.gather_all_loop
  refine If.loop _ (fun s => Stays a s.2.1) _ (fun s h => ?_) _ h
  unfold run.Run.gather_all_loop.body
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact gather_stays (by assumption) .. | refine If.next (gather_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem gather_all_stays (h : Stays a x) (m) : If (run.Run.gather_all x m) fun r => Stays a r.2.1 := by
  unfold run.Run.gather_all
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact gather_loop_stays (by assumption) .. | refine If.next (gather_loop_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem places_plan (it p v a b o) : If (run.Run.places_loop it p v a b o) fun r => r.1 = p := by
  unfold run.Run.places_loop
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold run.Run.places_loop.body
  repeat' first | exact If.done rfl | exact If.done trivial | (refine If.pair fun _ _ e => ?_; cases e) | refine If.skip fun _ => ?_ | split | dsimp only
theorem places_stays (h : Stays a x) (k) : If (run.Run.places x k) fun r => Stays a r.2 := by
  unfold run.Run.places
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact room_stays (by assumption) .. | refine If.next (room_stays (by assumption) ..) fun _ _ => ?_
    | (refine If.next (places_plan ..) ?_; rintro ⟨_, _, _⟩ rfl)
    | exact gather_all_stays (by assumption) .. | refine If.next (gather_all_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem judge_stays (h : Stays a x) (k c o) : If (run.after.Run.judge x k c o) fun r => Stays a r.1 := by
  unfold run.after.Run.judge
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact weight_stays (by assumption) .. | refine If.next (weight_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem round_stays (h : Stays a x) (k) : If (run.after.Run.round x k) fun r => Stays a r.2 := by
  unfold run.after.Run.round
  refine If.next (places_stays h _) fun ⟨_, y⟩ t => If.skip fun _ => ?_
  split
  swap
  · exact If.skip fun _ => If.done t
  refine If.skip fun _ => If.skip fun _ => If.next (P := fun z => Stays a z.1) ?_ fun ⟨_, _⟩ u => If.next (seal_stays u ..) fun ⟨_, _⟩ v => If.done v
  split
  · exact If.done t
  · exact judge_stays t ..
theorem all_tested_stays (h : Stays a x) (k) : If (run.Run.all_tested x k) fun r => Stays a r.2 := by
  unfold run.Run.all_tested
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem verdict_stays (h : Stays a x) (k) : If (run.Run.verdict x k) fun r => Stays a r.2 := by
  unfold run.Run.verdict
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact weight_stays (by assumption) .. | refine If.next (weight_stays (by assumption) ..) fun _ _ => ?_
    | exact all_tested_stays (by assumption) .. | refine If.next (all_tested_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem form_stays (h : Stays a x)  : If (run.Run.form x ) fun r => Stays a r.2 := by
  unfold run.Run.form
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem step_link_stays (h : Stays a x)  : If (run.Run.step_link x ) fun r => Stays a r.2 := by
  unfold run.Run.step_link
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem batch_stays (h : Stays a x) : If (run.Run.batch x) fun r => Stays a r := by
  unfold run.Run.batch
  refine If.skip fun _ => If.next (P := fun y => y.1 = x) (by split <;> exact If.done rfl) ?_
  rintro ⟨_, _⟩ rfl
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem hand_level_stays (h : Stays a x) (i) : If (run.Run.hand_level x i) fun r => Stays a r := by
  unfold run.Run.hand_level
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem hand_left_stays (h : Stays a x) (i) : If (run.Run.hand_left x i) fun r => Stays a r := by
  unfold run.Run.hand_left
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem hand_slots_stays (h : Stays a x) (i) : If (run.spread.Run.hand_slots x i) fun r => Stays a r :=
  (hand_slots_shape x i).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem prepare_loop_stays (h : Stays a x) (it ) : If (run.Run.prepare_loop it x ) fun r => Stays a r := by
  unfold run.Run.prepare_loop
  refine If.loop _ (fun s => Stays a s.2) _ (fun s h => ?_) _ h
  unfold run.Run.prepare_loop.body
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact hand_level_stays (by assumption) .. | refine If.next (hand_level_stays (by assumption) ..) fun _ _ => ?_
    | exact hand_left_stays (by assumption) .. | refine If.next (hand_left_stays (by assumption) ..) fun _ _ => ?_
    | exact hand_slots_stays (by assumption) .. | refine If.next (hand_slots_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem begin_ring_stays (h : Stays a x) (c i) : If (run.after.Run.begin_ring x c i) fun r => Stays a r := by
  unfold run.after.Run.begin_ring
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem begin_loop_stays (h : Stays a x) (it c) : If (run.after.Run.begin_check_loop it x c) fun r => Stays a r := by
  unfold run.after.Run.begin_check_loop
  refine If.loop _ (fun s => Stays a s.2) _ (fun s h => ?_) _ h
  unfold run.after.Run.begin_check_loop.body
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact begin_ring_stays (by assumption) .. | refine If.next (begin_ring_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem begin_check_stays (h : Stays a x) (c) : If (run.after.Run.begin_check x c) fun r => Stays a r := by
  unfold run.after.Run.begin_check
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact begin_loop_stays (by assumption) .. | refine If.next (begin_loop_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem level_active_stays (h : Stays a x) (i) : If (run.after.Run.level_active x i) fun r => Stays a r := by
  unfold run.after.Run.level_active
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem left_active_stays (h : Stays a x) (i) : If (run.after.Run.left_active x i) fun r => Stays a r := by
  unfold run.after.Run.left_active
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem active0_stays (h : Stays a x) (it ) : If (run.after.Run.prepare_active_loop0 it x ) fun r => Stays a r := by
  unfold run.after.Run.prepare_active_loop0
  refine If.loop _ (fun s => Stays a s.2) _ (fun s h => ?_) _ h
  unfold run.after.Run.prepare_active_loop0.body
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact begin_check_stays (by assumption) .. | refine If.next (begin_check_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem active1_stays (h : Stays a x) (it ) : If (run.after.Run.prepare_active_loop1 it x ) fun r => Stays a r := by
  unfold run.after.Run.prepare_active_loop1
  refine If.loop _ (fun s => Stays a s.2) _ (fun s h => ?_) _ h
  unfold run.after.Run.prepare_active_loop1.body
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact level_active_stays (by assumption) .. | refine If.next (level_active_stays (by assumption) ..) fun _ _ => ?_
    | exact left_active_stays (by assumption) .. | refine If.next (left_active_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem active_stays (h : Stays a x)  : If (run.after.Run.prepare_active x ) fun r => Stays a r := by
  unfold run.after.Run.prepare_active
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact active0_stays (by assumption) .. | refine If.next (active0_stays (by assumption) ..) fun _ _ => ?_
    | exact active1_stays (by assumption) .. | refine If.next (active1_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem prepare_stays (h : Stays a x)  : If (run.Run.prepare x ) fun r => Stays a r.2 := by
  unfold run.Run.prepare
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact prepare_firm_stays (by assumption) .. | refine If.next (prepare_firm_stays (by assumption) ..) fun _ _ => ?_
    | exact form_stays (by assumption) .. | refine If.next (form_stays (by assumption) ..) fun _ _ => ?_
    | exact step_link_stays (by assumption) .. | refine If.next (step_link_stays (by assumption) ..) fun _ _ => ?_
    | exact batch_stays (by assumption) .. | refine If.next (batch_stays (by assumption) ..) fun _ _ => ?_
    | exact prepare_loop_stays (by assumption) .. | refine If.next (prepare_loop_stays (by assumption) ..) fun _ _ => ?_
    | exact active_stays (by assumption) .. | refine If.next (active_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem prepared_stays (h : Stays a x) (k) : If (run.Run.prepared x k) fun r => Stays a r.2 := by
  unfold run.Run.prepared
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact prepare_stays (by assumption) .. | refine If.next (prepare_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem take_place_stays (h : Stays a x) (p b t c) : If (run.Run.take_place x p b t c) fun r => Stays a r.2.1 := by
  unfold run.Run.take_place
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem take_part_stays (h : Stays a x) (p b t c) : If (run.parts.Run.take_part x p b t c) fun r => Stays a r.2.1 :=
  (take_part_shape x p b t c).mono fun _ ⟨_, e⟩ => by rw [e]; exact h
theorem take_loop_stays (h : Stays a x) (it b c t u v) : If (run.Run.take_places_loop1 it x b c t u v) fun r => Stays a r.2.1 := by
  unfold run.Run.take_places_loop1
  refine If.loop _ (fun s => Stays a s.2.1) _ (fun s h => ?_) _ h
  unfold run.Run.take_places_loop1.body
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact take_place_stays (by assumption) .. | refine If.next (take_place_stays (by assumption) ..) fun _ _ => ?_
    | exact take_part_stays (by assumption) .. | refine If.next (take_part_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem take_places_stays (h : Stays a x) (b c) : If (run.Run.take_places x b c) fun r => Stays a r.2.1 := by
  unfold run.Run.take_places
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | exact take_loop_stays (by assumption) .. | refine If.next (take_loop_stays (by assumption) ..) fun _ _ => ?_
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem judged_stays (h : Stays a x) (i b) : If (run.after.Run.judged x i b) fun r => Stays a r.2 := by
  unfold run.after.Run.judged
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | refine If.skip fun _ => ?_ | split | dsimp only
theorem fold_plan (it p s v i c g) : If (run.after.Run.fold_active_loop it p s v i c g) fun r => r.1 = p := by
  unfold run.after.Run.fold_active_loop
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold run.after.Run.fold_active_loop.body
  repeat' first | exact If.done rfl | exact If.done trivial | (refine If.pair fun _ _ e => ?_; cases e) | refine If.skip fun _ => ?_ | split | dsimp only
theorem fold_stays (h : Stays a x) (i c) : If (run.after.Run.fold_active x i c) fun r => Stays a r.2.1 := by
  unfold run.after.Run.fold_active
  refine If.next (fold_plan ..) ?_
  rintro ⟨_, _, _, _⟩ rfl
  exact If.done h
theorem taken_plan (it p s v i c g) : If (run.Run.taken_loop it p s v i c g) fun r => r.1 = p := by
  unfold run.Run.taken_loop
  refine If.loop _ (fun _ => True) _ (fun s _ => ?_) _ trivial
  unfold run.Run.taken_loop.body
  repeat' first | exact If.done rfl | exact If.done trivial | (refine If.pair fun _ _ e => ?_; cases e) | refine If.skip fun _ => ?_ | split | dsimp only
theorem joined_stays (h : Stays a x) (k b) : If (run.Run.joined x k b) fun r => Stays a r.2 := by
  unfold run.Run.joined
  repeat' first
    | exact If.done (by assumption) | (refine If.pair fun _ _ e => ?_; cases e)
    | refine If.skip fun _ => ?_ | split | dsimp only

end Refine.Frazil.Chained
