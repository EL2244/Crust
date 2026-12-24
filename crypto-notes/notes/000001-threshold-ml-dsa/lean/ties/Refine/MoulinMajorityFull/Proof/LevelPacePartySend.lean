import Refine.MoulinMajorityFull.Proof.LevelPaceParty
import Refine.MoulinMajorityFull.Proof.LevelPaceState
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup} (K : Kem)

theorem uses_length' : uses.length = 38 := by rw [uses, Finset.length_toList]; rfl
theorem cost_arc (H : Here G) (o i j : Party G) : Cost (H.arc o i j) 76 := by
  unfold Here.arc
  refine ((cost_mapM (c := 2) (fun u => ?_) _ (le_of_eq uses_length')).next (c' := 0) (fun _ => cost_pure trivial) (by norm_num))
  dsimp only
  refine (Cost.map (c := 1) _ ?_).seq (c' := 1) ?_
  all_goals
    split_ifs
    · exact (cost_prfAt _ _ _).map _
    · split
      · exact (cost_gAt _ _).map _
      · exact cost_pure trivial
    · exact cost_pure trivial
theorem sc_headEnd (H : Here G) (hH : SmallH H) {l : Link G} (hl : l.task = H.l.task) (bad : Finset (Party G)) (y : Landing G) :
    SC SmallH (match ((H.echo.erase H.l.party).filter (· ∈ bad)).min with
      | some j => if H.l.task.attempts = 0 then lift (halt .fail) else do
          let _ ← lift (query (.leave (some (le 1 (H.l.task.number j))))); lift (halt .complaint)
      | none => do set { H with l := l, bare := true }; pure y : Run G (Landing G)) 0 := by
  split
  · split_ifs
    · exact sc_lift (cost_halt _)
    · exact (sc_lift (cost_leave _)).next (c' := 0) (fun _ => sc_lift (cost_halt _)) le_rfl
  · refine SC.next (c := 0) (c' := 0) (e := 0) (sc_set ?_) (fun _ => sc_pure trivial)
    exact ⟨hl ▸ hH.1, hl ▸ hH.2.1, hH.2.2.1, rfl⟩
theorem sc_takeHead (common private' : Bytes) : SC SmallH (Here.takeHead (G := G) common private') 131 := by
  unfold Here.takeHead
  refine SC.mono (Q := fun _ => True) (SC.bind (Q' := fun _ => True) (sc_get (c := 0)) (c' := 131) fun H hH => ?_) (by omega)
  have hb : H.bare = true := hH.2.2.2
  simp only [hb, if_true]
  split
  · split
    · refine (sc_lift (cost_entry H hH _ _)).next (c' := 3) (fun e => ?_) le_rfl
      refine (sc_lift (cost_need _)).next (c := 0) (c' := 3) (fun _ => ?_) le_rfl
      refine (sc_lift (cost_pure (Q := fun _ => True) trivial)).next (c := 0) (c' := 3) (fun bad => ?_) le_rfl
      refine (sc_lift (cost_ite (cost_hashAt _ _) (cost_pure trivial))).next (c := 1) (c' := 2) (fun rid => ?_) le_rfl
      refine (sc_lift (cost_hashAt _ _)).next (c := 1) (c' := 1) (fun dg => ?_) le_rfl
      refine (sc_lift (cost_ite (cost_gAt _ _) (cost_pure trivial))).next (c := 1) (c' := 0) (fun a => ?_) le_rfl
      refine (sc_lift (cost_need _)).next (c := 0) (c' := 0) (fun _ => ?_) le_rfl
      refine sc_headEnd H hH ?_ _ _
      rfl
    · refine SC.mono (Q := fun _ => True) (c := 3) ?_ (by norm_num)
      refine (sc_lift (cost_pure (Q := fun _ => True) trivial)).next (c := 0) (c' := 3) (fun bad => ?_) le_rfl
      refine (sc_lift (cost_ite (cost_hashAt _ _) (cost_pure trivial))).next (c := 1) (c' := 2) (fun rid => ?_) le_rfl
      refine (sc_lift (cost_hashAt _ _)).next (c := 1) (c' := 1) (fun dg => ?_) le_rfl
      refine (sc_lift (cost_ite (cost_gAt _ _) (cost_pure trivial))).next (c := 1) (c' := 0) (fun a => ?_) le_rfl
      refine (sc_lift (cost_need _)).next (c := 0) (c' := 0) (fun _ => ?_) le_rfl
      refine sc_headEnd H hH ?_ _ _
      rfl
  · exact sc_lift (cost_halt _)
theorem sc_takeTail (y : Landing G) : SC SmallH (Here.takeTail K y) 32768 := by
  unfold Here.takeTail
  refine SC.mono (Q := fun _ => True) (SC.bind (Q' := fun _ => True) (sc_get (c := 0)) (c' := 32768) fun H hH => ?_) (by omega)
  have hb : H.bare = true := hH.2.2.2
  simp only [hb, Bool.true_eq_false, and_false, if_false]
  refine SC.mono (Q := fun _ => True) (SC.bind (Q' := fun _ => True) (sc_lift (cost_pure (Q := fun H' => H' = H) rfl)) (c := 0) (c' := 32768) (fun H' e => ?_)) (by omega)
  subst H'
  have hp : ((H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party).length ≤ 128 := by
    have c : H.l.task.receiverList = [] := by rw [Task.receiverList, hH.2.1, sort_empty]
    rw [c, List.append_nil]; exact List.length_erase_le.trans hH.1
  refine (sc_lift (Q := fun _ => True) (c := 128 * 152) (cost_ite ((cost_mapM (c := 152) (fun j =>
    ((cost_arc _ _ _ _).map _).seq (cost_arc _ _ _ _)) _ hp)) (cost_pure trivial))).next (c' := 512) (fun named => ?_) (by norm_num)
  refine (sc_lift (Q := fun _ => True) (c := 64 * 8) (cost_ite ((cost_mapM (c := 8) (fun _ =>
    ((cost_each (m := 8) fun _ => cost_gAt _ _).mono (by norm_num)).map _) _ (by rw [List.length_zipIdx]; exact hH.2.2.1)))
    (cost_pure trivial))).next (c' := 0) (fun d => ?_) (by norm_num)
  refine (sc_lift (Q := fun _ => True) (c := 0) (cost_ite ?_ (cost_pure trivial))).next (c' := 0) (fun wd => ?_) le_rfl
  · intro t n; exact trivial
  refine SC.next (c := 0) (c' := 0) (e := 0) (sc_set ?_) (fun _ => sc_pure trivial)
  exact ⟨hH.1, hH.2.1, hH.2.2.1, hb⟩
end Refine.MoulinMajorityFull.Level
