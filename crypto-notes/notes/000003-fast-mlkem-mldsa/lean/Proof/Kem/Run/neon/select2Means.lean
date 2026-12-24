import Proof.Kem.Run.neon.select2Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem select2_means : Means Code.kem_neon "fastpq_kem_select2_neon" (select neon 768 0) :=
  select2.routine (F := noCalls) (Lanes.Claim.Yields.use (select_gives (by decide) (by decide +kernel)) select2Lanes.met (by decide +kernel) _)
end PQ.Kem.Run.neon
