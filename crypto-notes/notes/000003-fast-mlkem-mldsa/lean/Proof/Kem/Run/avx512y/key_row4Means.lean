import Proof.Kem.Run.avx512y.key_row4Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512y
theorem key_row4_means : Means Code.kem_avx512y "fastpq_kem_key_row_avx512y" (jobs avx512y 16 [keyRow avx512y 4]) :=
  key_row4.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨key_row4Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512y
