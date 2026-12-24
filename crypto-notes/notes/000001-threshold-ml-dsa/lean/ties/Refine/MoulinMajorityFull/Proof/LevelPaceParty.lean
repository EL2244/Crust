import Refine.MoulinMajorityFull.Proof.LandedMath
import Refine.MoulinMajorityFull.Proof.LevelPaceRun
import MoulinMajority.Proof.LinkCountField
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup}

def SmallH (H : Here G) : Prop := H.l.task.partyList.length ≤ 128 ∧ H.l.task.receivers = ∅ ∧ H.seeds.length ≤ 64 ∧ H.bare = true

theorem getD_le {α : Type} {L : List (List α)} {k : ℕ} (h : ∀ x ∈ L, x.length ≤ k) (n : ℕ) : (L.getD n []).length ≤ k := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : L[n]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? hx)
theorem rounds_le (t : MoulinMajority.Task G) : ∀ x ∈ t.rounds, x.length ≤ 4 := by
  have e : (t.rounds.map List.length).all (· ≤ 4) = true := by
    rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp [Task.rounds, checkRounds]
  intro x hx
  simpa using List.all_eq_true.1 e x.length (List.mem_map.2 ⟨x, hx, rfl⟩)
theorem fields_length (l : Link G) : l.fields.length ≤ 4 := by
  unfold Link.fields
  split_ifs
  · exact getD_le (rounds_le l.task) _
  · refine getD_le (fun x hx => ?_) _
    simp only [onlineRounds, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem partners_le (t : MoulinMajority.Task G) (i : Party G) (ho : t.partyList.length ≤ 128) (hn : t.receivers = ∅) : (t.partners i).length ≤ 128 := by
  have a := Linking.Count.dealers_le (t := t)
  have c : t.receiverList = [] := by rw [Task.receiverList, hn, sort_empty]
  unfold Task.partners; split_ifs <;> refine List.length_erase_le.trans ?_ <;> (try rw [c, List.append_nil]) <;> omega
theorem cost_entry (H : Here G) (hH : SmallH H) (b : Message G) (f : MoulinMajority.Field G) : Cost (H.entry b f) 128 := by
  cases f with
  | octets s =>
    simp only [Here.entry]
    split
    · refine ((cost_mapM (c := 1) (fun _ => (cost_gAt _ _).map _) _ (m := 64) ?_).map _).mono (by norm_num)
      rw [List.length_zipIdx]; exact hH.2.2.1
    · exact ((cost_mapM (c := 1) (fun _ => (cost_gAt _ _).map _) _ (partners_le _ _ hH.1 hH.2.1)).map _).mono (by norm_num)
    · exact cost_pure trivial
  | _ => simp only [Here.entry]; exact cost_pure trivial
theorem cost_message (H : Here G) (hH : SmallH H) (b : Message G) : Cost (H.message b) 512 := by
  unfold Here.message
  refine ((cost_mapM (c := 128) (fun f => ?_) _ ((List.length_filter_le _ _).trans (fields_length _))).map _).mono (by norm_num)
  refine (cost_entry H hH b f).next (c' := 0) (fun x => ?_) le_rfl
  have hb := hH.2.2.2
  split <;> simp only [hb, if_true] <;> exact cost_pure trivial
end Refine.MoulinMajorityFull.Level
