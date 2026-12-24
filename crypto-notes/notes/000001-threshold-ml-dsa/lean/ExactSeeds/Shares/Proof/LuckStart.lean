import ExactSeeds.Shares.Proof.InvDefs
/-! The invariant holds at the start. -/
noncomputable section
namespace ExactSeeds.Shares.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (Joined Going reqOf)
open Protocol (partsOf)
open scoped ENNReal
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {T : X.Tb}

theorem not_leads {u} : ¬ X.Leads m (fun _ => none) u := fun ⟨_, _, _, e, _⟩ => by cases e
theorem inv_start : Inv μ none X.leftStart X.rightStart := by
  have going (b) : ¬ Going (Protocol.State.start (Held.empty X.ρ) : X.St) b := fun ⟨_, e, _⟩ => by cases e
  have passed (b) : ¬ ExactSeeds.Proof.Passed (Protocol.State.start (Held.empty X.ρ) : X.St) b := fun ⟨_, e, _⟩ => by cases e
  have has (j r) : ¬ ExactSeeds.Proof.Has (Protocol.State.start (Held.empty X.ρ) : X.St) j r := fun ⟨_, e, _⟩ => by cases e
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact {
      reach := .start _
      reqs := rfl
      going := fun b => iff_of_false (fun h => h rfl) (going b)
      passed := fun b => iff_of_false id (passed b)
      known := fun _ => ⟨fun _ => rfl, going⟩
      tidy := ⟨fun _ _ _ _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ _ e => by cases e⟩
      length := fun _ => rfl
      corrupt := fun _ _ => rfl
      named := fun j r h => absurd h (has j r)
      shut := fun _ _ e => by cases e
      waits := fun _ _ _ e => by cases e
      runs := fun _ _ _ e => by cases e
      pend := fun _ _ _ e => by cases e
      said := fun _ _ h => absurd rfl h
      line := fun _ _ _ h => absurd h not_leads
      maced := fun _ j => iff_of_false (fun h => h rfl) fun ⟨r, h, _⟩ => has j r h
      tokens := fun _ _ e => by cases e }
  · exact {
      same := rfl
      filled := ⟨fun _ _ h => absurd h (going _), fun _ _ _ h => absurd h (going _)⟩
      safe := fun _ _ _ h => absurd h not_leads
      fair := ⟨id, id⟩
      sent := fun _ _ => rfl
      data := fun _ _ _ h => absurd h not_leads
      macs := fun _ _ h => absurd h not_leads
      macsNone := fun _ _ => iff_of_true rfl rfl
      record := fun _ _ _ h => absurd h.1 not_leads
      blank := fun _ _ _ => rfl
      vault := fun _ _ h => h.elim
      errors := fun _ _ h => absurd rfl h
      shift := fun _ _ _ h => absurd h.1 not_leads
      mark := fun _ _ _ h => absurd h.1 not_leads
      low := fun r v a g _ s c => by
        obtain ⟨j, hj, hc⟩ := ExactSeeds.Proof.honest_online X.fits.profile
          ((card_le_card X.fits.corrupt).trans X.G.plus.2.le) c
        obtain ⟨_, e, _⟩ := s j hj hc
        cases e
      band := fun _ _ _ _ _ _ _ _ ⟨_, e, _⟩ => by cases e }
end ExactSeeds.Shares.Proof.Setup
