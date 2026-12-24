import Proof.Top.Frames.Check
import Gen.Text.sha3
namespace PQ.Frames
open NistP.Edge
open Top (linked)
c_depths sha3Depths [linked Text.sha3] (fun _ => 528)
theorem sha3_frames : Below (linked Text.sha3) (fun _ => 528) "sha3" (Text.cleared.map promised) := .of sha3Depths (by decide +kernel) (by decide +kernel)
end PQ.Frames
