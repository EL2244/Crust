import Proof.Kem.Run.avx512y.bytes2Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512y
theorem bytes2_means : Means Code.kem_avx512y "fastpq_kem_bytes2_avx512y" (jobs avx512y 0 [noiseBytes 2 2]) :=
  bytes2.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨bytes2Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512y
