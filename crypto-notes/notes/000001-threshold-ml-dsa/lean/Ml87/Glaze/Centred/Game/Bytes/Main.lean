import Ml87.Glaze.Centred.Game.Bytes.Statement
import Ml87.Glaze.MoulinUnaided.Bytes.Main
/-! # The term for the hash, on bytes: the theorems -/
namespace Ml87.Glaze.Centred.Bytes
open Glaze.Game Glaze.Game.OnWire MoulinUnaided.EngineWire.Bytes

theorem game {G α} {F : Moulin.Engine.Face G} {Φ} (ρ) (K : Moulin.Engine.After F α) (A : MoulinUnaided.EngineWire.Attacker F Φ α) :
    openGame ρ K A = openFrom ρ limits desk K A := by unfold openGame openFrom wired; rfl
theorem cost : OnWire.Bytes.Cost := fun G α B F Φ W H ρ K A _ _ bytes sp => by
  have := onBytes G F Φ α B W H ρ limits desk K A bytes (fun _ => rfl) sp
  rw [← game] at this
  exact add_le_add_left (add_le_add_right this _) _
theorem needed : OnWire.Bytes.Needed := fun Γ C R α F Φ H K r S i j B v a bytes big few hi hj ne two => by
  rw [game]
  exact MoulinUnaided.EngineWire.Bytes.needed _ F Φ α H (OnEngine.rules r) limits desk K i j S 0 B v a bytes
    ⟨nofun, fun _ _ => by simp [Moulin.Engine.Setup.on], big, by decide, by decide, by decide⟩ hi hj ne few two
    fun _ => by simp [desk, limits, Nat.mod_one]
end Ml87.Glaze.Centred.Bytes
