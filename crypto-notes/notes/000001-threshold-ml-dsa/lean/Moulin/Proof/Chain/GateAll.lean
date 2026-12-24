import Moulin.Proof.Chain.GateGuard
import Moulin.Proof.Chain.GateMain
open Moulin.Proof.Test
namespace Moulin.Proof.Chain

theorem gates : Gates := Test.gates
theorem matrices : Matrices := Test.matrices
theorem guards (T : Common.Hop.Tools) : Guards := Test.guards T

end Moulin.Proof.Chain
