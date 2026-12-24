import Moulin.Proof.Majority.Roster.FlatUpBase
open MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {gs : Gates G} {z z' z₂ : State G} {r r' : ℕ}

theorem Grew.retag {relay} (h : Grew gs r relay True z z') (σ) : Grew gs r relay False z (CheckLayer.retag z' σ) := by
  obtain ⟨new, e, ne, run, recs⟩ := h
  obtain ⟨y, l, rfl⟩ := List.exists_cons_of_ne_nil (ne trivial)
  refine ⟨(y.1, y.2.1, y.2.2.1, σ) :: l, by simp [CheckLayer.retag, e], False.elim, by simpa using run, ?_⟩
  simpa [CheckLayer.retag] using recs
theorem Grew.head {relay} (h : Grew gs r relay True z z') : ∃ y l, z'.tags = y :: l ∧ y.2.1 = r := by
  obtain ⟨new, e, ne, run, _⟩ := h
  obtain ⟨y, l, rfl⟩ := List.exists_cons_of_ne_nil (ne trivial)
  exact ⟨y, _, e, run y (by simp)⟩
theorem Grew.weak {relay must must'} (h : Grew gs r relay must z z') (i : must' → must) : Grew gs r relay must' z z' :=
  let ⟨new, e, ne, rest⟩ := h; ⟨new, e, fun m => ne (i m), rest⟩
theorem Grew.refl {relay} : Grew gs r relay False z z := ⟨[], rfl, False.elim, by simp, by simp⟩
theorem Waved.refl : Waved r none z z := ⟨by simp, rfl⟩

end MoulinUnaided.Whole.Marking
