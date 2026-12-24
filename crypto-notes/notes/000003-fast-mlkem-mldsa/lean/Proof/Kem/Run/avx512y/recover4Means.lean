import Proof.Kem.Run.avx512y.recover4Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512y
theorem recover4_means : Means Code.kem_avx512y "fastpq_kem_recover4_avx512y" (jobs avx512y 0 [recover 4]) :=
  recover4.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨recover4Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512y
