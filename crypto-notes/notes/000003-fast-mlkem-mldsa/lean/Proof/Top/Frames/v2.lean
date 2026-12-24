import Proof.Top.Frames.Check
import Gen.Text.v2
namespace PQ.Frames
open NistP.Edge
open Top (linked)
c_depths v2Depths [linked Text.v2] (fun _ => 528)
theorem v2_frames : Below (linked Text.v2) (fun _ => 528) "v2" (Text.cleared.map promised) := .of v2Depths (by decide +kernel) (by decide +kernel)
end PQ.Frames
