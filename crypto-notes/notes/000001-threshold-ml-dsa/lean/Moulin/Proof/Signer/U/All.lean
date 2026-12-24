import Common.Hops.Proof.ToolsHold
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Signer.U.EndAll
import Moulin.Proof.Signer.U.EndParts
import Moulin.Proof.Signer.U.SwapCore
import Moulin.Proof.Signer.U.SwapLoop
import Moulin.Proof.Signer.U.ToldBack
import Moulin.Proof.Signer.U.ToldJudge
import Moulin.Proof.Signer.U.ToldTilt
import Moulin.Proof.Signer.U.TopJoin
import Moulin.Proof.Signer.U.UpMove
import Moulin.Proof.Signer.U.UpPlant
import Moulin.Proof.Signer.U.UpSplit
namespace Moulin.Proof.Firm
open Common.Hop (tools)
theorem bound_holds : Bound := bound_of tools (splits tools) (tests tools) (moves tools) (plants tools) (judges tools)
  (guards tools) (dithers tools) (tilts tools) (sets tools) (backs tools) counts (swaps tools) keys
  parts (loops tools) fresh (solves tools)
end Moulin.Proof.Firm
