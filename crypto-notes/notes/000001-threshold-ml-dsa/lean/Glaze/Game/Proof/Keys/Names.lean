import Glaze.Game.Proof.Keys.NamesReply
import Glaze.Game.Proof.Keys.NamesBegin
import Glaze.Game.Proof.Keys.NamesStart
import Glaze.Game.Proof.Keys.NamesTop
import Glaze.Game.Proof.Keys.NamesFlat
/-! # A name rarely comes twice -/
namespace Glaze.Game.OnKeys
open MoulinUnaided.EngineWire.PoolNames

theorem wires_of (hS : Shaped) : Wires := fun _ _ _ _ _ hG hρ => ⟨_, wires_of_moves hG fun x hx => by
  cases x with
  | base x => exact moves_base hG x
  | start j t => exact moves_start hS hG hρ j t (hx j t rfl)
  | «begin» c ns => exact moves_begin hG c ns
  | reply c r held sum tags => exact moves_reply hG c r held sum tags
  | pass c v tags => exact moves_pass hG c v tags
  | G x => exact moves_G hG x
  | key n i j k => exact moves_key hG n i j k⟩
theorem names_of (hP : Points) (hS : Shaped) (hU : Unique) : Names := names_from hP hU (holds_of (wires_of hS))

end Glaze.Game.OnKeys
