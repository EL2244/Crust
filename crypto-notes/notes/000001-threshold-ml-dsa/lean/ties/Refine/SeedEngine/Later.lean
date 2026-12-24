import Refine.SeedEngine.Statement.Later
import Refine.SeedEngine.Proof.After
import Refine.SeedEngine.Proof.CheckShort
import Refine.SeedEngine.Proof.Dot
import Refine.SeedEngine.Proof.Dots
import Refine.SeedEngine.Proof.Full
import Refine.SeedEngine.Proof.Full.Panels
import Refine.SeedEngine.Proof.Later
import Refine.SeedEngine.Witness.Dots
import Refine.SeedEngine.Witness.Follow
import Refine.SeedEngine.Witness.Judging
import Refine.SeedEngine.Witness.Started
import Refine.SeedEngine.Witness.States
/-! # The claims on sections 10 and 11 -/
namespace Refine.SeedEngine.Later
open Batch.Proof.Dots Batch.Proof.After Batch.Full Batch.Full.Code
theorem terms : Terms := ⟨entries_holds, laysOut_holds, dotsShort_holds, dotsBits_holds, picksLanes_holds, weighsShort_holds, furthers_holds,
  termsBits_holds, termsShort_holds, termsWhole_holds, weightShort_holds, shiftsShort_holds, joinsParts_holds, putsShort_holds,
  blindsShort_holds⟩
theorem checks : Checks := ⟨Batch.Check.Proof.joins_holds, Batch.Check.Proof.joinsShorts_holds, Batch.Check.Proof.joinsBits_holds,
  Batch.Check.Proof.wholeP_holds, Batch.Check.Proof.bigP_holds⟩
theorem builds : Builds :=
  ⟨firstCalls_holds, laterCalls_holds, runCalls_holds, Batch.Full.finishes_holds, least_holds, Batch.Full.closes_holds, grown_holds,
    ranged_holds, seats_holds⟩
theorem runs : Runs := ⟨extending_holds, verdicts_holds, relayGrows_holds, startsRuns_holds, staysSettled_holds, runsRounds_holds,
  servesCaller_holds, givesShort_holds, safeRuns_holds, takesInRange_holds⟩
theorem passing : Passing := ⟨Batch.Proof.Later.honestShort_holds, Batch.Check.Proof.checksLater_holds, Batch.Witness.judgingMet_holds⟩
theorem canHold : CanHold := ⟨Witness.batch_passes, Witness.early_grows, Witness.run_grows, Witness.started, Batch.Witness.States.since,
  Batch.Witness.States.gives, ⟨_, _, _, _, _, Batch.Witness.short_dot⟩, ⟨_, _, _, _, _, Batch.Witness.bit_dot⟩, _, _, _, Batch.Witness.groups⟩
theorem refines : Claim := ⟨terms, checks, builds, runs, passing, canHold⟩
end Refine.SeedEngine.Later
