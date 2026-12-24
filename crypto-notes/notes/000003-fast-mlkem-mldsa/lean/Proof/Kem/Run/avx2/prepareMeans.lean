import Proof.Kem.Run.avx2.prepareKeptLanes
import Proof.Kem.Run.avx2.prepareLanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx2
theorem prepare_means : Means Code.kem_avx2 "fastpq_kem_prepare_avx2" (jobs avx2 0 [prepare avx2 true, prepare avx2]) :=
  prepare.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨prepareKeptLanes.met, List.forall_mem_cons.2 ⟨prepareLanes.met, List.forall_mem_nil _⟩⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx2
