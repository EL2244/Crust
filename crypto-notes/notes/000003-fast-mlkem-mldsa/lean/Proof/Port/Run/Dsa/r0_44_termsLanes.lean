import Proof.Port.Run.Dsa.r0_44_terms
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes r0_44_terms.c0 r0_44_terms.fn (r0Claim S mldsa44)
theorem r0_44_terms.does : Does "fastpq_dsa_r0_44_terms_portable" { (r0 T 64 mldsa44 0).total with sig := (gathered (r0 T 64 mldsa44 0).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (r0_done (by decide +kernel) r0_44_terms.c0.met)) r0_44_terms.found r0_44_terms.own r0_44_terms.flat (by kernel_rfl) r0_44_terms.wf (by decide +kernel)
end PQ.Dsa.Portable
