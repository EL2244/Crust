import Proof.Top.Frames.Check
import Gen.Text.apple
namespace PQ.Frames
open NistP.Edge
open Top (linked)
c_depths appleDepths [linked Text.apple] (fun _ => 528)
theorem apple_frames : Below (linked Text.apple) (fun _ => 528) "apple" (Text.cleared.map promised) := .of appleDepths (by decide +kernel) (by decide +kernel)
end PQ.Frames
