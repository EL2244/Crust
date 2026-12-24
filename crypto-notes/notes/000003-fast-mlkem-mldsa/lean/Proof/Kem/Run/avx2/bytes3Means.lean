import Proof.Kem.Run.avx2.bytes3Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx2
theorem bytes3_means : Means Code.kem_avx2 "fastpq_kem_bytes3_avx2" (jobs avx2 0 [noiseBytes 3 3]) :=
  bytes3.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨bytes3Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx2
