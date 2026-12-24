import Proof.Top.Frames.Check
import Gen.Text.zen
namespace PQ.Frames
open NistP.Edge
open Top (linked)
c_depths zenDepths [linked Text.zen] (fun _ => 528)
theorem zen_frames : Below (linked Text.zen) (fun _ => 528) "zen" (Text.cleared.map promised) := .of zenDepths (by decide +kernel) (by decide +kernel)
end PQ.Frames
