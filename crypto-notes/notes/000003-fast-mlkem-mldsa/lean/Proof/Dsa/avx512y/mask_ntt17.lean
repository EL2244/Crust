import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Forward
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine mask_ntt17 Code.dsa_avx512y "fastpq_dsa_mask_ntt17_avx512y" (maskNtt (x86 8).target 64 mldsa44.γ1).sig
lanes mask_ntt17.c0 mask_ntt17.fn (maskNttClaim (x86 8) 17)
theorem mask_ntt17.means : Means Code.dsa_avx512y "fastpq_dsa_mask_ntt17_avx512y" (maskNtt (x86 8).target 64 mldsa44.γ1) :=
  mask_ntt17.routine (F := noCalls) (maskNtt_done (log := 17) (by decide +kernel) mask_ntt17.c0.met)
end PQ.Dsa.avx512y
