import Proof.Kem.Run.neon.key_row3Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem key_row3_means : Means Code.kem_neon "fastpq_kem_key_row3_neon" (jobs neon 64 [keyRow neon 3]) :=
  key_row3.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨key_row3Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
