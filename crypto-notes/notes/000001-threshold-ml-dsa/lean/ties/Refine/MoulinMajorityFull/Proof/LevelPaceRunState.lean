import Refine.MoulinMajorityFull.Proof.LandedMath
import Refine.MoulinMajorityFull.Proof.LevelPaceState
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup}

def Small (D : RunState G) : Prop := D.l.task.partyList.length ≤ 128 ∧ D.l.task.attempts ≤ 32

theorem cost_word (D : RunState G) : Cost D.word 1 := by
  unfold RunState.word
  refine cost_ite (cost_pure trivial) (cost_ite (cost_pure trivial) (cost_ite (cost_pure trivial)
    (cost_ite (cost_ite ?_ (cost_pure trivial)) (cost_ite ?_ (cost_pure trivial)))))
  all_goals exact (cost_ora _).map _
theorem cost_boarding (D : RunState G) : Cost D.boarding 1 := (cost_word D).map _
theorem seeds_length (D : RunState G) (i : Party G) : (D.seeds i).length ≤ max 4 D.l.task.attempts := by
  unfold RunState.seeds
  rw [List.length_zip, pieces_length, List.length_replicate]
  refine (min_le_right _ _).trans ?_
  unfold Task.audits; split_ifs <;> omega
theorem cost_fails (D : RunState G) (i : Party G) (h : Small D) : Cost (D.fails i) 32 := by
  unfold RunState.fails
  exact (cost_anyM (c := 1) (fun _ => (cost_gAt _ _).next (c' := 0) fun _ => cost_pure trivial) _
    ((seeds_length D i).trans (max_le (by decide) h.2))).mono (by omega)
theorem cost_dithers (D : RunState G) (i : Party G) (c : ℕ) (x : Bytes) : Cost (D.dithers i c x) 8 :=
  ((cost_each (m := 8) fun _ => cost_gAt _ _).mono (by omega)).map _
theorem rounders_length (D : RunState G) (h : Small D) : (D.l.task.rounders.sort (· ≤ ·)).length ≤ 128 := by
  rw [length_sort]; exact (List.toFinset_card_le _).trans ((List.length_take_le' _ _).trans h.1)
theorem cost_found {α : Type} (y : Told) : Cost (found y : Prg α) 0 :=
  (cost_leave _).next (c' := 0) fun _ => cost_halt _
theorem cost_audit (D : RunState G) (h : Small D) : Cost D.audit (2 ^ 16) := by
  unfold RunState.audit
  refine (cost_filterM (fun i => cost_fails D i h) _ (rounders_length D h)).next (c' := 128 * 256) (fun names => ?_) (by norm_num)
  refine cost_ite (cost_found (α := Unit) _) ?_
  refine (cost_mapM (c := 256) (fun i => Cost.map _ ((cost_mapM (c := 8) (fun _ => (cost_dithers _ _ _ _).map _) _
    ((seeds_length D i).trans (max_le (by decide) h.2))).mono (by norm_num))) _ (rounders_length D h)).next (c' := 0) (fun _ => cost_need _) (by norm_num)
theorem sc_after (lists spread : Bool) : SC Small (RunState.after (G := G) lists spread) (2 ^ 16) := by
  unfold RunState.after
  refine SC.mono (Q := fun _ => True) (SC.bind (Q' := fun _ => True) (sc_get (c := 0)) (c' := 2 ^ 16) fun D hD => ?_) (by omega)
  refine sc_ite (sc_ite (sc_lift (cost_audit D hD)) (sc_pure trivial)) ?_
  refine sc_ite (sc_lift (cost_found (α := Unit) _)) ?_
  split
  · exact sc_set hD
  · exact sc_lift (cost_found (α := Unit) _)
theorem sc_up {α : Type} {p : Prg α} {c : ℕ} {Q : α → Prop} (h : Cost p c Q) : SC Small (up p : AtRunState G α) c Q := sc_lift h
theorem sc_found {α : Type} (y : Told) {c : ℕ} : SC Small (up (found y : Prg α) : AtRunState G α) c :=
  sc_up ((cost_found y).mono (Nat.zero_le _))
theorem sc_landing (b : Board G) (spread : Bool) (got : Got) : SC Small (RunState.landing b spread got) 3 := by
  unfold RunState.landing
  refine SC.mono (Q := fun _ => True) (SC.bind (Q' := fun _ => True) (sc_get (c := 0)) (c' := 3) fun D hD => ?_) (by omega)
  split
  · dsimp only
    refine sc_ite ?_ ?_
    · exact sc_up (fun _ _ => trivial)
    refine sc_ite ?_ ?_
    · split
      · exact sc_pure trivial
      · exact sc_found _
    · refine (sc_lift (Q := fun _ => True) (c := 1) (cost_ite (cost_hashAt _ _) (cost_pure trivial))).next (c' := 2)
        (fun rid => ?_) le_rfl
      refine (sc_lift (Q := fun _ => True) (c := 1) (cost_hashAt _ _)).next (c' := 1) (fun dg => ?_) le_rfl
      refine (sc_lift (Q := fun _ => True) (c := 1) (cost_ite (cost_gAt _ _) (cost_pure trivial))).next (c' := 0)
        (fun a => ?_) le_rfl
      exact SC.next (c := 0) (c' := 0) (e := 0) (sc_set hD) (fun _ => sc_pure trivial)
  · exact sc_up (fun _ _ => trivial)
end Refine.MoulinMajorityFull.Level
