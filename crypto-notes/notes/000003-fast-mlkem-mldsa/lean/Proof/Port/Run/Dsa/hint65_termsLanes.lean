import Proof.Port.Run.Dsa.hint65_terms
import Proof.Port.DsaTransform
import Proof.Port.Flag
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes_flag hint65_terms.c0 hint65_terms.fn (hintClaim S mldsa65)
theorem hint65_terms.does : Does "fastpq_dsa_hint65_terms_portable" { (hint T 64 mldsa65 0).total with sig := (gathered (hint T 64 mldsa65 0).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (hint_done (by decide +kernel) hint65_terms.c0.met)) hint65_terms.found hint65_terms.own hint65_terms.flat (by kernel_rfl) hint65_terms.wf (by decide +kernel)
end PQ.Dsa.Portable
