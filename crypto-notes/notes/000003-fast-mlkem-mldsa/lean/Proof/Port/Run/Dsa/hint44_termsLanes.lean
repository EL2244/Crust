import Proof.Port.Run.Dsa.hint44_terms
import Proof.Port.DsaTransform
import Proof.Port.Flag
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes_flag hint44_terms.c0 hint44_terms.fn (hintClaim S mldsa44)
theorem hint44_terms.does : Does "fastpq_dsa_hint44_terms_portable" { (hint T 64 mldsa44 0).total with sig := (gathered (hint T 64 mldsa44 0).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (hint_done (by decide +kernel) hint44_terms.c0.met)) hint44_terms.found hint44_terms.own hint44_terms.flat (by kernel_rfl) hint44_terms.wf (by decide +kernel)
end PQ.Dsa.Portable
