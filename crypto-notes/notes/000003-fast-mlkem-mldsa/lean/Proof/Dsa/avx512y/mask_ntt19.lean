import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Forward
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine mask_ntt19 Code.dsa_avx512y "fastpq_dsa_mask_ntt19_avx512y" (maskNtt (x86 8).target 64 mldsa65.γ1).sig
lanes mask_ntt19.c0 mask_ntt19.fn (maskNttClaim (x86 8) 19)
theorem mask_ntt19.means : Means Code.dsa_avx512y "fastpq_dsa_mask_ntt19_avx512y" (maskNtt (x86 8).target 64 mldsa65.γ1) :=
  mask_ntt19.routine (F := noCalls) (maskNtt_done (log := 19) (by decide +kernel) mask_ntt19.c0.met)
end PQ.Dsa.avx512y
