import Proof.Kem.Run.avx512.prepareKeptLanes
import Proof.Kem.Run.avx512.prepareLanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512
theorem prepare_means : Means Code.kem_avx512 "fastpq_kem_prepare_avx512" (jobs avx512 0 [prepare avx512 true, prepare avx512]) :=
  prepare.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨prepareKeptLanes.met, List.forall_mem_cons.2 ⟨prepareLanes.met, List.forall_mem_nil _⟩⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512
