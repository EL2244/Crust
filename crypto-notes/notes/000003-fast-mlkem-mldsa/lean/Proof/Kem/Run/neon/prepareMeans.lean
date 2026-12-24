import Proof.Kem.Run.neon.prepareLanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem prepare_means : Means Code.kem_neon "fastpq_kem_prepare_neon" (jobs neon 0 [prepare neon]) :=
  prepare.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨prepareLanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
