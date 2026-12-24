import Common.Hops.Proof.ToolsHold
import Moulin.Proof.Chain.BridgeAll
import Moulin.Proof.Chain.DitherAll
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.GateAll
import Moulin.Proof.Chain.MoveAll
import Moulin.Proof.Chain.OneAll
import Moulin.Proof.Chain.SetAll
import Moulin.Proof.Chain.TopJoin
import Moulin.Proof.Circuit.Base1
namespace Moulin.Proof.Chain
open Common.Hop (tools)
theorem bound_holds : Bound := bound_of tools (splits tools) (tests tools) (moves_step tools) (plants tools) (guards tools)
  (dithers tools) (tilts tools gates) (sets tools) (swaps tools) ends profiles
end Moulin.Proof.Chain
