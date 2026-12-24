import Proof.Port.Run.Dsa.hint87_terms
import Proof.Port.DsaTransform
import Proof.Port.Flag
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes_flag hint87_terms.c0 hint87_terms.fn (hintClaim S mldsa87)
theorem hint87_terms.does : Does "fastpq_dsa_hint87_terms_portable" { (hint T 64 mldsa87 0).total with sig := (gathered (hint T 64 mldsa87 0).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (hint_done (by decide +kernel) hint87_terms.c0.met)) hint87_terms.found hint87_terms.own hint87_terms.flat (by kernel_rfl) hint87_terms.wf (by decide +kernel)
end PQ.Dsa.Portable
