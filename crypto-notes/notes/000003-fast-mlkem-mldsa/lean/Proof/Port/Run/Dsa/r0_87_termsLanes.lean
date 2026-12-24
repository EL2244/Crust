import Proof.Port.Run.Dsa.r0_87_terms
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes r0_87_terms.c0 r0_87_terms.fn (r0Claim S mldsa87)
theorem r0_87_terms.does : Does "fastpq_dsa_r0_87_terms_portable" { (r0 T 64 mldsa87 0).total with sig := (gathered (r0 T 64 mldsa87 0).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (r0_done (by decide +kernel) r0_87_terms.c0.met)) r0_87_terms.found r0_87_terms.own r0_87_terms.flat (by kernel_rfl) r0_87_terms.wf (by decide +kernel)
end PQ.Dsa.Portable
