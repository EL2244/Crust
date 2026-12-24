import Proof.Kem.Run.avx512y.row_inverse2KeptLanes
import Proof.Kem.Run.avx512y.row_inverse2Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512y
theorem row_inverse2_means : Means Code.kem_avx512y "fastpq_kem_row_inverse_avx512y" (jobs avx512y 0 [rowFirst avx512y 2 true, rowFirst avx512y 2]) :=
  row_inverse2.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨row_inverse2KeptLanes.met, List.forall_mem_cons.2 ⟨row_inverse2Lanes.met, List.forall_mem_nil _⟩⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512y
