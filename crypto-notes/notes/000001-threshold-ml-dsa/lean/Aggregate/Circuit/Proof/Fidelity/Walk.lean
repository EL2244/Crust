import Aggregate.Circuit.Proof.Fidelity.TranscriptRound
import Aggregate.Circuit.Proof.Fidelity.WalkMain

namespace Aggregate.Iop.Fidelity.Walk

theorem walk_sound : WalkStmt := walk_sound_of Transcript.rounds_chain

end Aggregate.Iop.Fidelity.Walk
