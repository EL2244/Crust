import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine aim44 Code.dsa_avx512y "fastpq_dsa_aim44_avx512y" (aims false 64 mldsa44.τ 1 512 []).sig
lanes aim44.c0 aim44.fn (aimClaim mldsa44.τ 1)
theorem aim44.means : Means Code.dsa_avx512y "fastpq_dsa_aim44_avx512y" (aims false 64 mldsa44.τ 1 512 []) :=
  aim44.routine (F := noCalls) (aims_done (by decide +kernel) aim44.c0.met)
end PQ.Dsa.avx512y
