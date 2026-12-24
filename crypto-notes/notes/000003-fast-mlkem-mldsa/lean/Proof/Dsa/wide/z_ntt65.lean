import Proof.Code.dsa_wide
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Forward
namespace PQ.Dsa.wide
open Spec.Dsa Lanes Isa
routine z_ntt65 Code.dsa_wide "fastpq_dsa_z_ntt65_wide" (zNtt (neon).target 160 mldsa65).sig
lanes z_ntt65.c0 z_ntt65.fn (zNttClaim (neon) mldsa65)
theorem z_ntt65.means : Means Code.dsa_wide "fastpq_dsa_z_ntt65_wide" (zNtt (neon).target 160 mldsa65) :=
  z_ntt65.routine (F := noCalls) (zNtt_done (by decide +kernel) z_ntt65.c0.met)
end PQ.Dsa.wide
