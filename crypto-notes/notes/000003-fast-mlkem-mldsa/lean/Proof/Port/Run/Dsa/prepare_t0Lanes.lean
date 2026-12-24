import Proof.Port.Run.Dsa.prepare_t0
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes prepare_t0.c0 prepare_t0.fn (prepareT0Claim S)
theorem prepare_t0.does : Does "fastpq_dsa_prepare_t0_portable" { (prepareT0 T 64) with sig := (gathered (prepareT0 T 64).sig) } :=
  Portable.does (prepareT0_done (by decide +kernel) prepare_t0.c0.met) prepare_t0.found prepare_t0.own prepare_t0.flat (by kernel_rfl) prepare_t0.wf (by decide +kernel)
end PQ.Dsa.Portable
