import Proof.Kem.Run.avx512y.unpack12Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512y
theorem unpack12_means : Means Code.kem_avx512y "fastpq_kem_unpack12_avx512y" (jobs avx512y 0 [unpack12]) :=
  unpack12.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨unpack12Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512y
