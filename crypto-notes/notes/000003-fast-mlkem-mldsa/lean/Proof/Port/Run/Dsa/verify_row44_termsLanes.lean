import Proof.Port.Run.Dsa.verify_row44_terms
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes verify_row44_terms.c0 verify_row44_terms.fn (verifyRowClaim S mldsa44)
theorem verify_row44_terms.does : Does "fastpq_dsa_verify_row44_terms_portable" { (verifyRow T 64 mldsa44 0).total with sig := (gathered (verifyRow T 64 mldsa44 0).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (verifyRow_done (by decide +kernel) verify_row44_terms.c0.met)) verify_row44_terms.found verify_row44_terms.own verify_row44_terms.flat (by kernel_rfl) verify_row44_terms.wf (by decide +kernel)
end PQ.Dsa.Portable
