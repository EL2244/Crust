import Proof.Kem.Run.avx2.select3Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx2
theorem select3_means : Means Code.kem_avx2 "fastpq_kem_select_avx2" (select avx2 1088 0) :=
  select3.routine (F := noCalls) (Lanes.Claim.Yields.use (select_gives (by decide) (by decide +kernel)) select3Lanes.met (by decide +kernel) _)
end PQ.Kem.Run.avx2
