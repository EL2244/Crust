import Proof.Kem.Run.avx512y.select2Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512y
theorem select2_means : Means Code.kem_avx512y "fastpq_kem_select_avx512y" (select avx512y 768 0) :=
  select2.routine (F := noCalls) (Lanes.Claim.Yields.use (select_gives (by decide) (by decide +kernel)) select2Lanes.met (by decide +kernel) _)
end PQ.Kem.Run.avx512y
