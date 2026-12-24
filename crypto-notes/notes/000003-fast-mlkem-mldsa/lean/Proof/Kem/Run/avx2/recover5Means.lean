import Proof.Kem.Run.avx2.recover5Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx2
theorem recover5_means : Means Code.kem_avx2 "fastpq_kem_recover5_avx2" (jobs avx2 0 [recover 5]) :=
  recover5.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨recover5Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx2
