import Proof.Kem.Run.avx2.bytes16Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx2
theorem bytes16_means : Means Code.kem_avx2 "fastpq_kem_bytes16_avx2" (jobs avx2 0 [noiseBytes 2 4]) :=
  bytes16.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨bytes16Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx2
