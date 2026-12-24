import Proof.Keccak.ShareCert
import Proof.Code.dsa_neon
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Carry
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine mask_ntt19_with Code.dsa_neon "fastpq_dsa_mask_ntt19_with_neon" (carrying (maskNtt (neon).target 160 mldsa65.γ1)).sig
lanes mask_ntt19_with.c0 mask_ntt19_with.fn (maskNttClaim (neon) 19)
keccak_share mask_ntt19_with.falseShare mask_ntt19_with (carried ((maskNtt (neon).target 160 mldsa65.γ1)).sig false)
keccak_share mask_ntt19_with.trueShare mask_ntt19_with (carried ((maskNtt (neon).target 160 mldsa65.γ1)).sig true)
theorem mask_ntt19_with.means : Means Code.dsa_neon "fastpq_dsa_mask_ntt19_with_neon" (carrying (maskNtt (neon).target 160 mldsa65.γ1)) :=
  mask_ntt19_with.routine (F := noCalls) (maskNttWith_done (log := 19) (by decide +kernel) mask_ntt19_with.c0.met mask_ntt19_with.falseShare.holds mask_ntt19_with.trueShare.holds)
end PQ.Dsa.neon
