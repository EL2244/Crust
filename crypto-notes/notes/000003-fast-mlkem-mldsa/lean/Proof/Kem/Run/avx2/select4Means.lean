import Proof.Kem.Run.avx2.select4Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx2
theorem select4_means : Means Code.kem_avx2 "fastpq_kem_select_avx2" (select avx2 1568 0) :=
  select4.routine (F := noCalls) (Lanes.Claim.Yields.use (select_gives (by decide) (by decide +kernel)) select4Lanes.met (by decide +kernel) _)
end PQ.Kem.Run.avx2
