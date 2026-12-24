import Proof.Kem.Run.avx2.select2Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx2
theorem select2_means : Means Code.kem_avx2 "fastpq_kem_select_avx2" (select avx2 768 0) :=
  select2.routine (F := noCalls) (Lanes.Claim.Yields.use (select_gives (by decide) (by decide +kernel)) select2Lanes.met (by decide +kernel) _)
end PQ.Kem.Run.avx2
