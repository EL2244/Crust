import Proof.Kem.Run.neon.select3Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem select3_means : Means Code.kem_neon "fastpq_kem_select3_neon" (select neon 1088 0) :=
  select3.routine (F := noCalls) (Lanes.Claim.Yields.use (select_gives (by decide) (by decide +kernel)) select3Lanes.met (by decide +kernel) _)
end PQ.Kem.Run.neon
