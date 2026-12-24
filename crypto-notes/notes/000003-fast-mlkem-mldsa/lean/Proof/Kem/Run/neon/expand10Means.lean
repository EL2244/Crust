import Proof.Kem.Run.neon.expand10Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem expand10_means : Means Code.kem_neon "fastpq_kem_expand10_neon" (jobs neon 0 [expandFirst 10]) :=
  expand10.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨expand10Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
