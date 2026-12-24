import Proof.Kem.Run.avx512.expand_prepare10Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512
theorem expand_prepare10_means : Means Code.kem_avx512 "fastpq_kem_expand_prepare10_avx512" (jobs avx512 8 [expandPrepare avx512 10]) :=
  expand_prepare10.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨expand_prepare10Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512
