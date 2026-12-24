import Proof.Keccak.ShareCert
import Proof.Code.dsa_neon
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Carry
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine mask_ntt17_with Code.dsa_neon "fastpq_dsa_mask_ntt17_with_neon" (carrying (maskNtt (neon).target 160 mldsa44.γ1)).sig
lanes mask_ntt17_with.c0 mask_ntt17_with.fn (maskNttClaim (neon) 17)
keccak_share mask_ntt17_with.falseShare mask_ntt17_with (carried ((maskNtt (neon).target 160 mldsa44.γ1)).sig false)
keccak_share mask_ntt17_with.trueShare mask_ntt17_with (carried ((maskNtt (neon).target 160 mldsa44.γ1)).sig true)
theorem mask_ntt17_with.means : Means Code.dsa_neon "fastpq_dsa_mask_ntt17_with_neon" (carrying (maskNtt (neon).target 160 mldsa44.γ1)) :=
  mask_ntt17_with.routine (F := noCalls) (maskNttWith_done (log := 17) (by decide +kernel) mask_ntt17_with.c0.met mask_ntt17_with.falseShare.holds mask_ntt17_with.trueShare.holds)
end PQ.Dsa.neon
