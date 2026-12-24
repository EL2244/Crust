import Proof.Kem.Run.avx512y.row_inverse3KeptLanes
import Proof.Kem.Run.avx512y.row_inverse3Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512y
theorem row_inverse3_means : Means Code.kem_avx512y "fastpq_kem_row_inverse_avx512y" (jobs avx512y 0 [rowFirst avx512y 3 true, rowFirst avx512y 3]) :=
  row_inverse3.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨row_inverse3KeptLanes.met, List.forall_mem_cons.2 ⟨row_inverse3Lanes.met, List.forall_mem_nil _⟩⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512y
