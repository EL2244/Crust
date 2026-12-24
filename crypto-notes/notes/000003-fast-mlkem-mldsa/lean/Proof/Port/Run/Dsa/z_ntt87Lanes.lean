import Proof.Port.Run.Dsa.z_ntt87
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes z_ntt87.c0 z_ntt87.fn (zNttClaim S mldsa87)
theorem z_ntt87.does : Does "fastpq_dsa_z_ntt87_portable" { (zNtt T 64 mldsa87) with sig := (gathered (zNtt T 64 mldsa87).sig) } :=
  Portable.does (zNtt_done (by decide +kernel) z_ntt87.c0.met) z_ntt87.found z_ntt87.own z_ntt87.flat (by kernel_rfl) z_ntt87.wf (by decide +kernel)
end PQ.Dsa.Portable
