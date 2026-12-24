import Proof.Kem.Run.avx512.recover5_4KeptLanes
import Proof.Kem.Run.avx512.recover5_4Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512
theorem recover5_4_means : Means Code.kem_avx512 "fastpq_kem_recover5_avx512" (jobs avx512 8 [decrypt avx512 4 5 true, decrypt avx512 4 5]) :=
  recover5_4.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨recover5_4KeptLanes.met, List.forall_mem_cons.2 ⟨recover5_4Lanes.met, List.forall_mem_nil _⟩⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512
