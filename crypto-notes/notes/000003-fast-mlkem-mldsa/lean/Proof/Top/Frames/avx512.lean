import Proof.Top.Frames.Check
import Gen.Text.avx512
namespace PQ.Frames
open NistP.Edge
open Top (linked)
c_depths avx512Depths [linked Text.avx512] (fun _ => 528)
theorem avx512_frames : Below (linked Text.avx512) (fun _ => 528) "avx512" (Text.cleared.map promised) := .of avx512Depths (by decide +kernel) (by decide +kernel)
end PQ.Frames
