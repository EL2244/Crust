import Rime.Mldsa87.Proof.GainsPairs
import Rime.Mldsa87.Proof.ToolPairEnter
import Rime.Mldsa87.Proof.ToolPairGlue
import Rime.Mldsa87.Proof.ToolPairWalk
namespace Quantum
open Quantum.Deep.Pairs in
theorem collidePairs : CollidePairs := collidePairs_of (core calls enters)
end Quantum
namespace Rime
theorem meetsPaired : MeetsPaired := meetsPaired_of Quantum.collidePairs
end Rime
