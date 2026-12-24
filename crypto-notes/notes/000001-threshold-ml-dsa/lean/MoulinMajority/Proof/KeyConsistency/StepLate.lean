import MoulinMajority.Proof.KeyConsistency.AboveReveal
import MoulinMajority.Proof.KeyConsistency.StepLateWell
noncomputable section
namespace MoulinMajority.Key
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}

theorem step_well (parts : Parts) (fronts : Fronts) (firsts : Firsts) (kept : Kept') (ok : G.Ok) (x : Move G) (z : Upst G)
    (a : ℕ → Omega) (h : z.Clauses g) (_ha : ∀ m, a m ≠ 0 → RevealsAt g x z m) :
    ∀ r ∈ (upStep0 g x (z.plant a)).support, r.2.2.2 = false → ∃ ds, Well r.2.1 g r.2.2.1 ds := by
  obtain ⟨ds, hw⟩ := h.well
  exact step_well_of parts fronts firsts kept ok x (z.plant a) (well_plant ok hw a)
theorem wellLate : WellLate := wellLate_of
end MoulinMajority.Key
