import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine hint_c87 Code.dsa_avx512 "fastpq_dsa_hint_c87_avx512" (aims false 64 mldsa87.τ 2 1600 [.scratch 4096]).sig
lanes hint_c87.c0 hint_c87.fn (aimClaim mldsa87.τ 2)
theorem hint_c87.means : Means Code.dsa_avx512 "fastpq_dsa_hint_c87_avx512" (aims false 64 mldsa87.τ 2 1600 [.scratch 4096]) :=
  hint_c87.routine (F := noCalls) (aims_done (by decide +kernel) hint_c87.c0.met)
end PQ.Dsa.avx512
