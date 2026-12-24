import Proof.Port.Run.Dsa.transform_c
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes transform_c.c0 transform_c.fn (bytesClaim id S.cScale S.cBound 0 1 [])
theorem transform_c.does : Does "verify_c" { (readyHat) with sig := (gathered (readyHat).sig) } :=
  Portable.does (transform_done (by decide +kernel) transform_c.c0.met) transform_c.found transform_c.own transform_c.flat (by kernel_rfl) transform_c.wf (by decide +kernel)
end PQ.Dsa.Portable
