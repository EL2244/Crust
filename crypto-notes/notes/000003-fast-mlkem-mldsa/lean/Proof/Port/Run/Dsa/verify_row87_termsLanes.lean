import Proof.Port.Run.Dsa.verify_row87_terms
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes verify_row87_terms.c0 verify_row87_terms.fn (verifyRowClaim S mldsa87)
theorem verify_row87_terms.does : Does "fastpq_dsa_verify_row87_terms_portable" { (verifyRow T 64 mldsa87 0).total with sig := (gathered (verifyRow T 64 mldsa87 0).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (verifyRow_done (by decide +kernel) verify_row87_terms.c0.met)) verify_row87_terms.found verify_row87_terms.own verify_row87_terms.flat (by kernel_rfl) verify_row87_terms.wf (by decide +kernel)
end PQ.Dsa.Portable
