import Glaze.Game.Quantum.Proof.Sessions.TiedTop
import Glaze.Game.Quantum.Proof.Sessions.TiedStep
import Glaze.Game.Quantum.Proof.Sessions.TiedIdeal
import Glaze.Game.Quantum.Proof.Sessions.TiedLight
import Glaze.Game.Quantum.Proof.Sessions.TiedCommit
import Glaze.Game.Quantum.Proof.Sessions.TiedReveal
import Glaze.Game.Quantum.Proof.Sessions.TiedScore
import Glaze.Game.Quantum.Proof.Sessions.TiedAnswer
/-! # Over the last desk, the game is the classical one around the translator -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
open Pairing

theorem tied : Tied := tied_of_keeps fun Γ hρ F x => by
  have hN : Γ.ρ.N ≤ 256 := (by decide : ∀ ρ ∈ rows, ρ.N ≤ 256) _ hρ
  rcases x with x | ⟨i, run, c | x⟩ | i | ⟨c, x⟩
  · exact keeps_oracle F x
  · exact keeps_command F i run c
  · refine keeps_step F ?_ i run
    cases x
    exacts [join_ok _ _ _, ready_ok _, stepOk_commit F _ _, stepOk_reveal hN _ _ _ _, stepOk_score F _ _ _, prove_ok _ _ _ _, stepOk_answer F _ _]
  · exact keeps_corrupt F i
  · exact keeps_ideal F c x

end Glaze.Game.Quantum.Sessions
