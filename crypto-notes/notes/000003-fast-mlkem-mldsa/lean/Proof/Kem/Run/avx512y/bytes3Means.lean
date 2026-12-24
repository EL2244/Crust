import Proof.Kem.Run.avx512y.bytes3Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512y
theorem bytes3_means : Means Code.kem_avx512y "fastpq_kem_bytes3_avx512y" (jobs avx512y 0 [noiseBytes 3 3]) :=
  bytes3.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨bytes3Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512y
