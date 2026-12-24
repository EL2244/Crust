import Proof.Port.Run.Dsa.prepare_t1
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes prepare_t1.c0 prepare_t1.fn (prepareT1Claim S)
theorem prepare_t1.does : Does "fastpq_dsa_prepare_t1_portable" { (prepareT1 T 64) with sig := (gathered (prepareT1 T 64).sig) } :=
  Portable.does (prepareT1_done (by decide +kernel) prepare_t1.c0.met) prepare_t1.found prepare_t1.own prepare_t1.flat (by kernel_rfl) prepare_t1.wf (by decide +kernel)
end PQ.Dsa.Portable
