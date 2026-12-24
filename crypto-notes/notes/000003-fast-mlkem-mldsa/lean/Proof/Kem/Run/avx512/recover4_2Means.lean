import Proof.Kem.Run.avx512.recover4_2KeptLanes
import Proof.Kem.Run.avx512.recover4_2Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512
theorem recover4_2_means : Means Code.kem_avx512 "fastpq_kem_recover4_avx512" (jobs avx512 8 [decrypt avx512 2 4 true, decrypt avx512 2 4]) :=
  recover4_2.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨recover4_2KeptLanes.met, List.forall_mem_cons.2 ⟨recover4_2Lanes.met, List.forall_mem_nil _⟩⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512
