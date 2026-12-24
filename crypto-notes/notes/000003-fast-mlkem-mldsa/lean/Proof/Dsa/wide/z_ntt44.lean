import Proof.Code.dsa_wide
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Forward
namespace PQ.Dsa.wide
open Spec.Dsa Lanes Isa
routine z_ntt44 Code.dsa_wide "fastpq_dsa_z_ntt44_wide" (zNtt (neon).target 160 mldsa44).sig
lanes z_ntt44.c0 z_ntt44.fn (zNttClaim (neon) mldsa44)
theorem z_ntt44.means : Means Code.dsa_wide "fastpq_dsa_z_ntt44_wide" (zNtt (neon).target 160 mldsa44) :=
  z_ntt44.routine (F := noCalls) (zNtt_done (by decide +kernel) z_ntt44.c0.met)
end PQ.Dsa.wide
