import RobustTables.Proof.Rate.JoinSigns
import RobustTables.Proof.Rate.SignWalk
import RobustTables.Proof.Rate.SignSums
import RobustTables.Proof.Rate.LowMiss
import RobustTables.Proof.Rate.LowMissEach
import RobustTables.Proof.Rate.Verifying
import RobustTables.Proof.Rate.NoiseTails
import RobustTables.Proof.Rate.InTime
import RobustTables.Proof.Rate.Rough

/-! # How often tested positions give a signature, but for the count of hints -/
namespace RobustTables
open Rate

theorem verifiedOften : VerifiedOften := verifiedOften_of signOk beneathSigns verifying (fewRough_of noiseTails inGoodTime)
theorem lowMissSmall : LowMissSmall := Rate.lowMiss_le
theorem lowMissRare : LowMissRare := Rate.lowMissRare

end RobustTables
