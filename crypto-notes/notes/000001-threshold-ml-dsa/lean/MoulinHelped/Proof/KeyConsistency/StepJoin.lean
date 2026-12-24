import MoulinHelped.Proof.KeyConsistency.AboveRevealFirst
import MoulinHelped.Proof.KeyConsistency.StepWorldFit
import MoulinHelped.Proof.KeyConsistency.StepZero
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}
namespace Key

theorem inv_kept (keeps : Keeps) (planned : Planned) (passed : AllCommitted) (parts : Parts) (fronts : Fronts) (firsts : Firsts)
    (kept : Kept') (ok : G.Ok) (x : Move G) (z : Upst G) (a : ℕ → Omega) (hz : Upst.Inv g z)
    (ha : ∀ m, a m ≠ 0 → RevealsAt g x z m) : ∀ r ∈ (upStep0 g x (z.plant a)).support, Upst.Inv g r.2 := by
  intro r hr
  refine ⟨step_sane keeps planned passed ok x z a hz ha r hr,
    step_makes keeps planned passed ok x z a hz ha r hr, ?_⟩
  rcases hz.2.2 with hl | hc
  · exact .inl (SW.upLost0 g x (z.plant a) hl r hr)
  · cases hrl : r.2.2.2
    · obtain ⟨ds, hw⟩ := MoulinHelped.Key.step_well parts fronts firsts kept ok x z a hc ha r hr hrl
      exact .inr {
        tots := step_tots keeps planned passed ok x z a hz ha r hr hrl
        fit := SW.fit_of_well passed planned ok hw
        zero := MoulinHelped.Key.step_zero keeps planned passed ok x z a hz hc ha r hr hrl
        well := MoulinHelped.Key.step_well parts fronts firsts kept ok x z a hc ha r hr hrl
        first := MoulinHelped.Key.step_first keeps planned passed ok x z a hc ha r hr hrl }
    · exact .inl rfl
end Key
end MoulinHelped
