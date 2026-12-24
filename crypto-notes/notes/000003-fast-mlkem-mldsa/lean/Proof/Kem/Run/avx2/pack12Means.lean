import Proof.Kem.Run.avx2.pack12Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx2
theorem pack12_means : Means Code.kem_avx2 "fastpq_kem_pack12_avx2" (jobs avx2 0 [pack12 avx2]) :=
  pack12.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨pack12Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx2
