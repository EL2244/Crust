import Proof.Port.Run.Dsa.z_87_terms
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes z_87_terms.c0 z_87_terms.fn (zClaim S mldsa87)
lanes z_87_terms.c1 z_87_terms.fn (zClaim' S mldsa87)
theorem z_87_terms.does : Does "fastpq_dsa_z_87_terms_portable" { (z T 64 mldsa87 0).total with sig := (gathered (z T 64 mldsa87 0).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (z_done (by decide +kernel) z_87_terms.c0.met z_87_terms.c1.met)) z_87_terms.found z_87_terms.own z_87_terms.flat (by kernel_rfl) z_87_terms.wf (by decide +kernel)
end PQ.Dsa.Portable
