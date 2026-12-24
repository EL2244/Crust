import Proof.Kem.Run.avx2.row_inverse2KeptLanes
import Proof.Kem.Run.avx2.row_inverse2Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx2
theorem row_inverse2_means : Means Code.kem_avx2 "fastpq_kem_row_inverse_avx2" (jobs avx2 0 [rowFirst avx2 2 true, rowFirst avx2 2]) :=
  row_inverse2.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨row_inverse2KeptLanes.met, List.forall_mem_cons.2 ⟨row_inverse2Lanes.met, List.forall_mem_nil _⟩⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx2
