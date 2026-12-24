import Proof.Port.Run.Dsa.z_65_terms
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes z_65_terms.c0 z_65_terms.fn (zClaim S mldsa65)
lanes z_65_terms.c1 z_65_terms.fn (zClaim' S mldsa65)
theorem z_65_terms.does : Does "fastpq_dsa_z_65_terms_portable" { (z T 64 mldsa65 0).total with sig := (gathered (z T 64 mldsa65 0).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (z_done (by decide +kernel) z_65_terms.c0.met z_65_terms.c1.met)) z_65_terms.found z_65_terms.own z_65_terms.flat (by kernel_rfl) z_65_terms.wf (by decide +kernel)
end PQ.Dsa.Portable
