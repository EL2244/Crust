import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine hint_c44 Code.dsa_avx512y "fastpq_dsa_hint_c44_avx512y" (aims false 64 mldsa44.τ 2 1600 [.scratch 4096]).sig
lanes hint_c44.c0 hint_c44.fn (aimClaim mldsa44.τ 2)
theorem hint_c44.means : Means Code.dsa_avx512y "fastpq_dsa_hint_c44_avx512y" (aims false 64 mldsa44.τ 2 1600 [.scratch 4096]) :=
  hint_c44.routine (F := noCalls) (aims_done (by decide +kernel) hint_c44.c0.met)
end PQ.Dsa.avx512y
