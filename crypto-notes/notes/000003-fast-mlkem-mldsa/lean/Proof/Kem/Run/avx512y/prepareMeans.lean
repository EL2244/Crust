import Proof.Kem.Run.avx512y.prepareKeptLanes
import Proof.Kem.Run.avx512y.prepareLanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512y
theorem prepare_means : Means Code.kem_avx512y "fastpq_kem_prepare_avx512y" (jobs avx512y 0 [prepare avx512y true, prepare avx512y]) :=
  prepare.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨prepareKeptLanes.met, List.forall_mem_cons.2 ⟨prepareLanes.met, List.forall_mem_nil _⟩⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512y
