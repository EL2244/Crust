import Proof.Top.Frames.Check
import Gen.Text.avx512y
namespace PQ.Frames
open NistP.Edge
open Top (linked)
c_depths avx512yDepths [linked Text.avx512y] (fun _ => 528)
theorem avx512y_frames : Below (linked Text.avx512y) (fun _ => 528) "avx512y" (Text.cleared.map promised) := .of avx512yDepths (by decide +kernel) (by decide +kernel)
end PQ.Frames
