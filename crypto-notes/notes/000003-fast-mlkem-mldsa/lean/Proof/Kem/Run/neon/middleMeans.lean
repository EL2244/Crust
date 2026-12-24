import Proof.Kem.Run.neon.middleLanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem middle_means : Means Code.kem_neon "fastpq_kem_middle_neon" (jobs neon 48 [middle]) :=
  middle.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨middleLanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
