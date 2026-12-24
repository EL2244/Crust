import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine hint_c65 Code.dsa_avx512y "fastpq_dsa_hint_c65_avx512y" (aims false 64 mldsa65.τ 2 1600 [.scratch 4096]).sig
lanes hint_c65.c0 hint_c65.fn (aimClaim mldsa65.τ 2)
theorem hint_c65.means : Means Code.dsa_avx512y "fastpq_dsa_hint_c65_avx512y" (aims false 64 mldsa65.τ 2 1600 [.scratch 4096]) :=
  hint_c65.routine (F := noCalls) (aims_done (by decide +kernel) hint_c65.c0.met)
end PQ.Dsa.avx512y
