import LargeTables.Proof.Wire.Moves.Join
import LargeTables.Proof.Wire.Moves.Flat
import LargeTables.Proof.Wire.Moves.Dead
import LargeTables.Proof.Wire.Moves.Blinds
import LargeTables.Proof.Wire.Moves.StreamsTop

/-! # From pads to locks on the second host -/
namespace LargeTables.Wire

theorem moves : Moves := Moves.moves_of Moves.stepFlat Moves.Dead.stepDead Moves.stepBlinds Moves.stepStreams

end LargeTables.Wire
