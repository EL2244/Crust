import Glaze.Game.Proof.RimeKeys.Agrees
import Glaze.Game.Proof.RimeKeys.Hides
import Glaze.Game.Proof.RimeKeys.Writes
import Glaze.Game.Proof.RimeKeys.Merges
import Glaze.Game.Proof.RimeKeys.Simulated
import Glaze.Game.Proof.RimeKeys.Pick
import Glaze.Game.Proof.RimeKeys.Single
import Glaze.Game.Proof.RimeKeys.Top
import Glaze.Game.Proof.RimeKeys.Runs
import Glaze.Game.Proof.RimeKeys.Finds
import Glaze.Game.Proof.RimeKeys.SignsAfter
/-! # Glaze under Rime's key generation: the theorems -/
namespace Glaze.Game.RimeKeys.Main

theorem plants : Plants := Plant.plants_of Plant.costs Plant.agrees Plant.hides Plant.writes Plant.merges Plant.simulated
theorem picks : Picks := RimeKeys.picks
theorem single : Single := singleHolds
theorem unforged : Unforged := unforged_of plants picks single
theorem passRates : PassRates := RimeKeys.passRates
theorem closedKeys : ClosedKeys := closedKeys_of unforged
theorem figure : Figure := RimeKeys.figure
theorem completes : Completes := RimeKeys.completes
theorem signsAfter : SignsAfter := RimeKeys.signsAfter
theorem leaks : Leaks := ⟨recovers, narrower⟩
theorem finds : Finds := RimeKeys.finds
theorem rushes : Rushes := RimeKeys.rushes
theorem usurps : Usurps := RimeKeys.usurps
theorem readyMet : ∀ ρ ∈ rows, ρ.T = ρ.N → ∀ c ∈ checks ρ, ∀ L,
    Ready { ρ.written L with Δ := ρ.trier c.1 L } (tried ρ c.1) (Generated.guessed { Numbers.proved (2 ^ 72) (2 ^ 64) (2 ^ 128) (2 ^ 80) with R := 1 }) ∧
    OneProgram (tried ρ c.1) (fun _ => tried ρ c.1) ∧ 0 < passRate (tried ρ c.1) := ready_met

end Glaze.Game.RimeKeys.Main
