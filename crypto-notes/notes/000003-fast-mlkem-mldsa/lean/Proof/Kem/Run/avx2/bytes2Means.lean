import Proof.Kem.Run.avx2.bytes2Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx2
theorem bytes2_means : Means Code.kem_avx2 "fastpq_kem_bytes2_avx2" (jobs avx2 0 [noiseBytes 2 2]) :=
  bytes2.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨bytes2Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx2
