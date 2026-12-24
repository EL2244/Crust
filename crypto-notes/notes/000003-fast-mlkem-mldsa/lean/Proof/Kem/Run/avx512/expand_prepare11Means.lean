import Proof.Kem.Run.avx512.expand_prepare11Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512
theorem expand_prepare11_means : Means Code.kem_avx512 "fastpq_kem_expand_prepare11_avx512" (jobs avx512 8 [expandPrepare avx512 11]) :=
  expand_prepare11.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨expand_prepare11Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512
