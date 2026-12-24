import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Forward
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine z_ntt87 Code.dsa_avx512y "fastpq_dsa_z_ntt87_avx512y" (zNtt (x86 8).target 64 mldsa87).sig
lanes z_ntt87.c0 z_ntt87.fn (zNttClaim (x86 8) mldsa87)
theorem z_ntt87.means : Means Code.dsa_avx512y "fastpq_dsa_z_ntt87_avx512y" (zNtt (x86 8).target 64 mldsa87) :=
  z_ntt87.routine (F := noCalls) (zNtt_done (by decide +kernel) z_ntt87.c0.met)
end PQ.Dsa.avx512y
