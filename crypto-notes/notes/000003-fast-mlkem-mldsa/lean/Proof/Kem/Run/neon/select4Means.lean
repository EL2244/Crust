import Proof.Kem.Run.neon.select4Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem select4_means : Means Code.kem_neon "fastpq_kem_select4_neon" (select neon 1568 0) :=
  select4.routine (F := noCalls) (Lanes.Claim.Yields.use (select_gives (by decide) (by decide +kernel)) select4Lanes.met (by decide +kernel) _)
end PQ.Kem.Run.neon
