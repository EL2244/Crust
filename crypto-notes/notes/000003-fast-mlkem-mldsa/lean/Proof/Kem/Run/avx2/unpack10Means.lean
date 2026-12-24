import Proof.Kem.Run.avx2.unpack10Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx2
theorem unpack10_means : Means Code.kem_avx2 "fastpq_kem_unpack10_avx2" (jobs avx2 0 [expandFirst 10]) :=
  unpack10.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨unpack10Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx2
