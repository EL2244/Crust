import Proof.Kem.Run.neon.expand11Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem expand11_means : Means Code.kem_neon "fastpq_kem_expand11_neon" (jobs neon 16 [expandFirst 11]) :=
  expand11.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨expand11Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
