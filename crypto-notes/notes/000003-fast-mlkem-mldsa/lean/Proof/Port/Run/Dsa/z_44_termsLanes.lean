import Proof.Port.Run.Dsa.z_44_terms
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes z_44_terms.c0 z_44_terms.fn (zClaim S mldsa44)
lanes z_44_terms.c1 z_44_terms.fn (zClaim' S mldsa44)
theorem z_44_terms.does : Does "fastpq_dsa_z_44_terms_portable" { (z T 64 mldsa44 0).total with sig := (gathered (z T 64 mldsa44 0).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (z_done (by decide +kernel) z_44_terms.c0.met z_44_terms.c1.met)) z_44_terms.found z_44_terms.own z_44_terms.flat (by kernel_rfl) z_44_terms.wf (by decide +kernel)
end PQ.Dsa.Portable
