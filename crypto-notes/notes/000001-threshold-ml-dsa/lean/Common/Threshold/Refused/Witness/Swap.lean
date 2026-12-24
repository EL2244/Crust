import Common.Threshold.Refused.Witness.Won
import Common.Threshold.Refused.Witness.SwapSpec
/-! # The witness and the control for the swap -/
noncomputable section
namespace Common.Threshold.Refused.Witness
open Classical Finset Function
open scoped ENNReal
variable {step : Command toy ⊕ Unit → Bool × Bool → Option Bool × Bool × Bool}

/-- With machine true honest, the key is protected on the log with voided commands, and its line is its committee. -/
theorem voided_home {w : Log (scheme step)} (hi : ¬ w.Corrupt true) (strict) :
    (static step).Protects w.voided strict home ∧ ∀ h, (static step).Line w.voided strict home h → h = home := by
  have p := (swap_plain _ _ _ (scheme step) (static step)).1 w strict home
  refine ⟨(p.2.2 fun _ _ u => u.1).2 ⟨.inl rfl, ?_⟩, fun h => (p.1 h).1⟩
  have := few (al := fun _ _ _ _ => True) (P := fun _ => False) hi id
  simp only [false_or] at this
  exact ⟨Nat.lt_succ_of_le this, this⟩
theorem swapWon : SwapWon := by
  have met : (static marking).Deaf := ⟨fun _ _ _ => rfl, fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  have c (b) : ¬ (start marking {false} b).log.Corrupt true := by simp [start_corrupt]
  refine ⟨met, fun told h => ?_, fun level => ?_⟩
  · have a := h (start marking {false} fun _ => false) ⟨fun _ => .ret (), fun u => u (fun _ => false) rfl⟩
    by_cases t : told (start marking {false} fun _ => false).log true 0 home ⟨0, ∅, 0⟩ ()
    · have := a.refuses true 0 _ _ _ () (c _) t
      rw [step_eq] at this
      cases this
    · exact a.accepts true 0 _ _ _ () (c _) t rfl
  have strict : (static marking).adv .closed {false} ((static marking).unapproved level).voided spoils = 1 := by
    refine adv_const (c := 1) fun b => (told_first b _).trans ((val_unapproved ..).trans (if_pos ?_))
    have v := voided_home (mt (next_corrupt (i := true) (run := 0) (x := .inl leave)).1 (c b)) (strictAt level)
    refine ⟨v.1, fun h l => ?_⟩
    obtain rfl := v.2 h l
    have hi : ¬ (next (start marking {false} b) true 0 (.inl leave)).log.voided.Corrupt true := by
      simp [Log.voided, Log.Corrupt, next, start, Log.add]
    have no (c r) : ¬ (next (start marking {false} b) true 0 (.inl leave)).log.voided.Approved c r := by
      simp [Log.voided, Log.Approved, Log.Party, Log.Started, next, start, Log.add, leave, voided]
    fin_cases level
    · exact fun ⟨_, _, _, _, u⟩ => no _ _ u
    · exact not_enough hi fun ⟨_, _, u⟩ => no _ _ u
    · exact fun ⟨_, _, u⟩ => not_enough hi (no _ _) u
    · exact fun ⟨_, _, u, _⟩ => not_enough hi (no _ _) u
    · exact fun ⟨_, _, u, _⟩ => not_enough hi (no _ _) u
  refine ⟨adv_const (c := 0) fun b => (told_first b _).trans ((val_unapproved ..).trans (if_neg fun u => ?_)), strict,
    (swap_exact _ _ _ _ _ _ met ..).symm.trans strict⟩
  exact (lost_first b).not_protects _ ⟨_, _, next_started ..⟩ u.1
theorem needsDeaf : NeedsDeaf := by
  have won : (static sly).adv .closed {false} (named (static sly)).voided peek = 1 := by
    refine adv_const (c := 1) fun b => ?_
    have c : ¬ (start sly {false} b).log.Corrupt true := by simp [start_corrupt]
    refine (rest_runs (al := fun _ _ _ _ => True) (i := true) (run := 0) (x := .inl leave)
      ⟨c, trivial, fun _ _ => start_started _ _ _ _ _⟩ _).trans ?_
    refine (rest_runs (i := true) (run := 0) (x := .inr ()) ⟨mt next_corrupt.1 c, trivial, nofun⟩ _).trans ?_
    refine (val_named _).trans (if_pos ⟨(voided_home (fun u => c (next_corrupt.1 (next_corrupt.1 u))) _).1, fun i => ?_⟩)
    show _ = ((next (next (start sly {false} b) true 0 (.inl leave)) true 0 (.inr ())).state i).1
    cases i
    · rw [next_other (i := true) (j := false) nofun, next_other (i := true) (j := false) nofun]; simp [bits, seen, start]
    · simp only [next_state]; simp [bits, start, sly]
  refine ⟨fun met => ?_, ⟨_, won⟩, needsKept.2.2⟩
  have := (won.symm.trans (swap_exact _ _ _ _ _ _ met ..)).trans_le (needsKept.2.2 _)
  norm_num at this
end Common.Threshold.Refused.Witness
