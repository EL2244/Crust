import Proof.Kem.Run.neon.row3Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem row3_means : Means Code.kem_neon "fastpq_kem_row3_neon" (jobs neon 64 [rowFirst neon 3]) :=
  row3.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨row3Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
