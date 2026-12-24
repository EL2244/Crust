import Proof.Code.dsa_neon
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Forward
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine z_ntt65 Code.dsa_neon "fastpq_dsa_z_ntt65_neon" (zNtt (neon).target 160 mldsa65).sig
lanes z_ntt65.c0 z_ntt65.fn (zNttClaim (neon) mldsa65)
theorem z_ntt65.means : Means Code.dsa_neon "fastpq_dsa_z_ntt65_neon" (zNtt (neon).target 160 mldsa65) :=
  z_ntt65.routine (F := noCalls) (zNtt_done (by decide +kernel) z_ntt65.c0.met)
end PQ.Dsa.neon
