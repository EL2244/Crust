import Proof.Top.Frames.Check
import Gen.Text.neon
namespace PQ.Frames
open NistP.Edge
open Top (linked)
c_depths neonDepths [linked Text.neon] (fun _ => 528)
theorem neon_frames : Below (linked Text.neon) (fun _ => 528) "neon" (Text.cleared.map promised) := .of neonDepths (by decide +kernel) (by decide +kernel)
end PQ.Frames
