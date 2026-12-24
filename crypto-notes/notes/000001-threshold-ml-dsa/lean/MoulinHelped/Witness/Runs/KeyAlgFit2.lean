import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Witness.Runs.KeyLate
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (D₀ : Transcript G)

theorem walk_two_spread (i : Party G) (γ0 γ1 : Broadcast G × (Party G → Vals)) {c1 : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) :
    ∃ m k, (walkLog g (keyQ t D₀ i) [γ0, γ1]).2 = .send m k ∧ m.spread = true ∧
      ∀ o, (m.body o).toCoordinator = cut (1536, 0) (publicVectorShares (g (Ora.a (rhoOf fun l => (c1 0 l).1))) o) := by
  simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, Option.elim, keyLate_pure]
  exact ⟨_, _, rfl, rfl, fun _ => rfl⟩

end MoulinHelped.Witness
