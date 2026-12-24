import Proof.Kem.Run.avx512.select2Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512
theorem select2_means : Means Code.kem_avx512 "fastpq_kem_select_avx512" (select avx512 768 0) :=
  select2.routine (F := noCalls) (Lanes.Claim.Yields.use (select_gives (by decide) (by decide +kernel)) select2Lanes.met (by decide +kernel) _)
end PQ.Kem.Run.avx512
