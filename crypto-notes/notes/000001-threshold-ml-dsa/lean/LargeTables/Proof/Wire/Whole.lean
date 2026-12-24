import LargeTables.Proof.Wire.Ends.Join
import LargeTables.Proof.Wire.Ends.Wp
import LargeTables.Proof.Wire.Ends.Strictly
import LargeTables.Proof.Wire.Ends.Counts
import LargeTables.Proof.Wire.Ends.Real
import LargeTables.Proof.Wire.Ends.Relay
import LargeTables.Proof.Wire.Pads
import LargeTables.Proof.Wire.SwapTop
import LargeTables.Proof.Wire.SwapProper
import LargeTables.Proof.Wire.Moves
import LargeTables.Proof.Wire.Rare
import LargeTables.Proof.Wire.Thin

/-! # The translator is sound -/
namespace LargeTables.Wire
open Ends

theorem translates : Translates :=
  Ends.translates_of (fun _ _ h => by have := h.majority; have := h.two; omega) stepPads stepProper swap moves rare stepLean
    (partFair partAlways (partStrictly partAlways)) (partReal partAlways) partCounts (partRelay partAlways)

end LargeTables.Wire
