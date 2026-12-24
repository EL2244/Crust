import Proof.Code.dsa_wide
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Forward
namespace PQ.Dsa.wide
open Spec.Dsa Lanes Isa
routine z_ntt87 Code.dsa_wide "fastpq_dsa_z_ntt87_wide" (zNtt (neon).target 160 mldsa87).sig
lanes z_ntt87.c0 z_ntt87.fn (zNttClaim (neon) mldsa87)
theorem z_ntt87.means : Means Code.dsa_wide "fastpq_dsa_z_ntt87_wide" (zNtt (neon).target 160 mldsa87) :=
  z_ntt87.routine (F := noCalls) (zNtt_done (by decide +kernel) z_ntt87.c0.met)
end PQ.Dsa.wide
