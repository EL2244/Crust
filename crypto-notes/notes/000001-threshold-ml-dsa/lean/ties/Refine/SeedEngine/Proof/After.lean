import Refine.SeedEngine.Proof.After.Served
import Refine.SeedEngine.Proof.After.Caller
import Refine.SeedEngine.Proof.After.Gifts
import Refine.SeedEngine.Proof.After.InRange
import Refine.SeedEngine.Proof.After.Shorts
import Refine.SeedEngine.Proof.After.Safe
/-! # The claims on runs after the message
extending_holds, verdicts_holds, relayGrows_holds, startsRuns_holds, staysSettled_holds, runsRounds_holds, servesCaller_holds,
givesShort_holds, putsShort_holds and takesInRange_holds stand in the files above. -/
namespace Refine.SeedEngine.Batch.Proof.After
theorem safeRuns_holds : SafeRuns := SafeRun.safeRuns_of staysSettled_holds runsRounds_holds startsRuns_holds
end Refine.SeedEngine.Batch.Proof.After
