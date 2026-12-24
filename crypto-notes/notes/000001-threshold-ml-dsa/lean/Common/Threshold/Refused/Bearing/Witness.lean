import Common.Threshold.Refused.Bearing.Spec
import Common.Threshold.Refused.Witness.Swap
import Common.Threshold.Refused.Proof.Bearing
/-! # The witness and the control for the model that bears all corrupt parties -/
noncomputable section
namespace Common.Threshold.Refused.Witness
open Classical Finset Function
open Common.Threshold.Refused.Proof (protects_bearing new_bearing)

theorem bearingWon : BearingWon := fun level => by
  refine ⟨adv_const (c := 0) fun b => (told_first b _).trans ((val_unapproved ..).trans (if_neg fun u => ?_)),
    adv_const (c := 1) fun b => (told_first b _).trans ((val_ret ((True ∧ _) ∧ _)).trans
      (if_pos ⟨⟨trivial, protects_bearing.2 (.inl rfl)⟩, new_bearing.2 fun h l => ?_⟩))⟩
  · exact (lost_first b).not_protects _ ⟨_, _, next_started ..⟩ u.1
  have hi : ¬ (next (start once {false} b) true 0 (.inl leave)).log.Corrupt true := by
    simp [Log.Corrupt, next, start, Log.add]
  obtain rfl : h = home := by
    cases l with
    | first => rfl
    | next _ _ _ u => obtain ⟨_, -, _, _, -, u⟩ := u; simp [Log.Noted, next, start, Log.add] at u
  have no (c r) : ¬ (next (start once {false} b) true 0 (.inl leave)).log.Approved c r := by
    simp [Log.Approved, Log.Party, Log.Started, next, start, Log.add, leave]
  fin_cases level
  · exact fun ⟨_, _, _, _, u⟩ => no _ _ u
  · exact not_enough hi fun ⟨_, _, u⟩ => no _ _ u
  · exact fun ⟨_, _, u⟩ => not_enough hi (no _ _) u
  · exact fun ⟨_, _, u, _⟩ => not_enough hi (no _ _) u
  · exact fun ⟨_, _, u, _⟩ => not_enough hi (no _ _) u
theorem bearingNeedsProof : BearingNeedsProof := by
  refine ⟨⟨peek, adv_const (c := 1) fun b => ?_⟩, needsKept.2.2⟩
  have c : ¬ (start sly {false} b).log.Corrupt true := by simp [start_corrupt]
  refine (rest_runs (al := fun _ _ _ _ => True) (i := true) (run := 0) (x := .inl leave)
    ⟨c, trivial, fun _ _ => start_started _ _ _ _ _⟩ _).trans ?_
  refine (rest_runs (i := true) (run := 0) (x := .inr ()) ⟨mt next_corrupt.1 c, trivial, nofun⟩ _).trans ?_
  refine (val_ret _).trans (if_pos ⟨protects_bearing.2 (.inl rfl), fun i => ?_⟩)
  show _ = ((next (next (start sly {false} b) true 0 (.inl leave)) true 0 (.inr ())).state i).1
  cases i
  · rw [next_other (i := true) (j := false) nofun, next_other (i := true) (j := false) nofun]; simp [bits, seen, start]
  · simp only [next_state]; simp [bits, start, sly]
end Common.Threshold.Refused.Witness
