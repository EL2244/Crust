import Proof.Kem.Run.neon.row2Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem row2_means : Means Code.kem_neon "fastpq_kem_row2_neon" (jobs neon 48 [rowFirst neon 2]) :=
  row2.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨row2Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
