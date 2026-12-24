import Proof.Kem.Run.avx512y.select4Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512y
theorem select4_means : Means Code.kem_avx512y "fastpq_kem_select_avx512y" (select avx512y 1568 0) :=
  select4.routine (F := noCalls) (Lanes.Claim.Yields.use (select_gives (by decide) (by decide +kernel)) select4Lanes.met (by decide +kernel) _)
end PQ.Kem.Run.avx512y
