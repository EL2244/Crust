import Proof.Kem.Run.avx512y.key_row3Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512y
theorem key_row3_means : Means Code.kem_avx512y "fastpq_kem_key_row_avx512y" (jobs avx512y 16 [keyRow avx512y 3]) :=
  key_row3.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨key_row3Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512y
