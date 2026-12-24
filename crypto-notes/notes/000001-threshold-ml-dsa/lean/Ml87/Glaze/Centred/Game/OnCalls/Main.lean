import Ml87.Glaze.Centred.Game.OnCalls.Statement
import Ml87.Glaze.MoulinUnaided.Bytes.Tested.Main
/-! # The term for collisions at single calls of the hash: the theorems -/
set_option maxRecDepth 8000
namespace Ml87.Glaze.Centred.OnCalls
open Glaze.Game MoulinUnaided.EngineWire.Bytes
variable {G α} {F : Moulin.Engine.Face G} {Φ} (ρ) (K : Moulin.Engine.After F α)

theorem wireGame (A : MoulinUnaided.EngineWire.Attacker F Φ α) : OnWire.openGame ρ K A = openFrom ρ OnWire.limits OnWire.desk K A := by
  unfold OnWire.openGame openFrom OnWire.wired; rfl
theorem wire : Glaze.Game.OnCalls.Wire := fun _ _ _ _ _ _ bytes _ _ _ _ _ =>
  ⟨fun a => by rw [wireGame]; exact wire_le bytes (fun _ => rfl) a, behind_inForm _ _⟩
end Ml87.Glaze.Centred.OnCalls
