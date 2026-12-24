import Proof.Top.Frames.Check
import Gen.Text.avx2
namespace PQ.Frames
open NistP.Edge
open Top (linked)
c_depths avx2Depths [linked Text.avx2] (fun _ => 528)
theorem avx2_frames : Below (linked Text.avx2) (fun _ => 528) "avx2" (Text.cleared.map promised) := .of avx2Depths (by decide +kernel) (by decide +kernel)
end PQ.Frames
