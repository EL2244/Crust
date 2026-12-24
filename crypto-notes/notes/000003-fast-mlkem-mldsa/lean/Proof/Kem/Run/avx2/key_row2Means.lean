import Proof.Kem.Run.avx2.key_row2Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx2
theorem key_row2_means : Means Code.kem_avx2 "fastpq_kem_key_row_avx2" (jobs avx2 16 [keyRow avx2 2]) :=
  key_row2.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨key_row2Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx2
