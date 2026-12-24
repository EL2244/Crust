import ExactSeeds.Robust.Proof.InvDefs
/-! The invariant holds at the start. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Luck
open Classical Finset Function Common Engine Relation
open scoped ENNReal
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {T : X.Tb}

theorem not_leads {u} : ¬ X.Leads m (fun _ => none) u := by
  rintro (⟨_, _, _, _, e, _⟩ | ⟨_, _, _, _, e, _⟩) <;> cases e
theorem inv_start : Inv μ none X.leftStart X.rightStart := by
  have going (b) : ¬ Going (State.start (Held.empty X.ρ) : X.St) b := fun ⟨_, e, _⟩ => by cases e
  have passed (b) : ¬ Passed (State.start (Held.empty X.ρ) : X.St) b := fun ⟨_, e, _⟩ => by cases e
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact {
      reach := .start _
      reqs := rfl
      going := fun b => iff_of_false (fun h => h rfl) (going b)
      passed := fun b => iff_of_false id (passed b)
      known := fun _ => ⟨fun _ => rfl, going⟩
      shown := fun _ h => h.elim (fun h => absurd rfl h) fun ⟨_, e⟩ => by cases e
      tidy := ⟨fun _ _ _ _ _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ _ e => by cases e⟩
      length := fun _ => rfl
      named := fun _ _ h => by cases h
      shut := fun _ _ e => by cases e
      tasks := fun _ _ _ _ e => by cases e
      pend := fun _ _ _ e => by cases e
      said := fun _ _ h => absurd rfl h
      line := fun _ _ _ h => absurd h not_leads
      ended := fun _ _ h => by cases h
      freed := fun _ => id
      seats := fun _ _ _ e => by cases e
      seated := fun _ _ h => absurd h not_leads
      tight := fun _ h => h.elim
      apart := fun _ _ _ _ _ e => by cases e
      here := fun _ _ _ e => by cases e }
  · exact {
      same := rfl
      tally := rfl
      answers := rfl
      filled := ⟨fun _ _ h => absurd h (going _), fun _ _ _ h => absurd h (going _)⟩
      safe := ⟨fun _ _ _ h => absurd h not_leads, fun _ _ _ _ e => by cases e⟩
      fair := ⟨fun h => h.elim id id, id⟩
      sent := fun _ _ h => absurd h not_leads
      stray := fun _ _ h => absurd rfl h
      made := fun _ _ => rfl
      data := fun _ _ _ _ h => absurd h not_leads
      closed := fun _ => rfl
      sound := fun _ _ _ h => absurd h not_leads
      record := fun _ _ _ h => absurd h.1 not_leads
      blank := fun _ _ _ => rfl
      vault := fun _ _ h => h.elim
      errors := fun _ _ h => absurd rfl h
      shift := fun _ _ _ _ h => absurd h.1 not_leads
      mark := fun _ _ _ _ h => absurd h.1 not_leads
      low := fun _ _ _ _ _ _ _ ⟨_, e, _⟩ => by cases e
      band := fun _ _ _ _ _ _ _ _ ⟨_, e, _⟩ => by cases e }
end ExactSeeds.Robust.Proof.Setup.Luck
