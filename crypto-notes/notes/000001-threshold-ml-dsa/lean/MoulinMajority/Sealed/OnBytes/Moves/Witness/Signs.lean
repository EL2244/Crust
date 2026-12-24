import MoulinMajority.Sealed.OnBytes.Moves.Witness.SignsRun
import MoulinMajority.Sealed.OnBytes.Moves.Witness.SignsScriptKey
import MoulinMajority.Sealed.OnBytes.Moves.Witness.SignsScriptBatch
import MoulinMajority.Sealed.OnBytes.Moves.Witness.SignsScriptPhase
import MoulinMajority.Sealed.OnBytes.Moves.Witness.WonProof
/-! # The witness of a run on bytes that signs after a move -/
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
theorem signs_on_bytes : Signs := Seen.signs_of Seen.keyPart Seen.batchPart Seen.phasePart
theorem won_on_bytes : Won := won_of signs_on_bytes
end MoulinMajority.Sealed.OnBytes.Moves.Making
