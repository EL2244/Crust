import Proof.Port.Run.Dsa.r0_65_terms
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes r0_65_terms.c0 r0_65_terms.fn (r0Claim S mldsa65)
theorem r0_65_terms.does : Does "fastpq_dsa_r0_65_terms_portable" { (r0 T 64 mldsa65 0).total with sig := (gathered (r0 T 64 mldsa65 0).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (r0_done (by decide +kernel) r0_65_terms.c0.met)) r0_65_terms.found r0_65_terms.own r0_65_terms.flat (by kernel_rfl) r0_65_terms.wf (by decide +kernel)
end PQ.Dsa.Portable
