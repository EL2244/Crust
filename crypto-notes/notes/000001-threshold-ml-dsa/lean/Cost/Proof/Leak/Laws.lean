import Cost.Proof.Leak.Interface
import Cost.Proof.Leak.Walk
import Cost.Proof.Leak.Ladder
import Cost.Proof.Leak.Rest
import Cost.Proof.Leak.Cell
import Cost.Proof.Leak.Steps
import Cost.Proof.Leak.WalkCode
import Cost.Proof.Leak.Begun
/-! # The laws of the leak machine on whole numbers -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function

theorem solver_law (large : Bool) {D : Hinted Prop} {v : ℕ} (hD : Capped D v) (hv : v ≤ 2 ^ 64)
    (hk : ∀ A t, Keeps (machine large) (1 / 2 ^ 26) (D A t) (fun _ => none) (machine large).first) :
    |World.rom.mlwe65 ((machine large).onGrid (grid large) D) - World.rom.mlwe65 (solver large D)| ≤ (v + 1) / 2 ^ 490 :=
  solver_near drawNear restNear ladderNear cellNear supports walkNear (fun g => by rw [fracPart_grid]; exact ⟨fun _ => rfl, fun _ => rfl⟩) large hD hv hk
theorem gauss_near : GaussNear := gaussNear ladderNear
theorem key_near : KeyNear := keyNear solver_law
end Cost.Leak
