import ExactSeeds.SlotBatch.Proof.Joined.Top
import ExactSeeds.SlotBatch.Proof.Joined.TopClaims
import ExactSeeds.SlotBatch.Proof.Joined.Hop
import ExactSeeds.SlotBatch.Proof.Joined.Clash
import ExactSeeds.SlotBatch.Proof.Joined.Guess
import ExactSeeds.SlotBatch.Proof.Joined.Miss
import ExactSeeds.SlotBatch.Proof.Joined.CountsPlay
import ExactSeeds.SlotBatch.Proof.Joined.CountsClerk
import ExactSeeds.SlotBatch.Proof.Joined.Relabel
import ExactSeeds.SlotBatch.Proof.Joined.Tidy
import ExactSeeds.SlotBatch.Proof.Joined.Start
import ExactSeeds.SlotBatch.Proof.Joined.Engine
import ExactSeeds.SlotBatch.Proof.Joined.Batch
import ExactSeeds.SlotBatch.Proof.Joined.Item
import ExactSeeds.SlotBatch.Proof.Joined.Run
import ExactSeeds.SlotBatch.Proof.Joined.Rules
import ExactSeeds.SlotBatch.Proof.Joined.PointsResponse
import ExactSeeds.SlotBatch.Proof.Joined.UsableHost
import ExactSeeds.SlotBatch.Proof.Joined.UsableMarks
import ExactSeeds.SlotBatch.Proof.Joined.UsableStarts
import ExactSeeds.Main
import ExactSeeds.SlotBatch.Proof.Prep.All
import ExactSeeds.SlotRuns.Main
import SeedEngine.Main
import SeedEngine.Plain.Main
/-! # The steps put together -/
namespace ExactSeeds.SlotBatch.Joined.Proof

theorem toWatched : ToWatched := toWatched_of SeedEngine.realizesSampled Prep.realizes Prep.prepares Prep.matched batch_forms
theorem stays : Stays := stays_of tidyStays
theorem steps : Steps :=
  steps_of (stepStart_of joinRenamed usableStays marksStay tidyStays)
    (stepBatch_of (engineStep_of tidyStays) tidyStays rulesRenamed usableStays marksStay responseTrue)
    (stepItem_of usableStays marksStay) (stepRun_of rulesRenamed pointsTrue responseTrue usableStays marksStay)
theorem reduces : Reduces := reduces_of toWatched clashRare guessRare noMiss playCounts relabel steps stays starts
theorem unforgeable : Unforgeable := unforgeable_of reduces counted SlotRuns.unforgeable bounded online_asks
theorem asWritten : AsWritten := asWritten_of reduces counted SlotRuns.reduces ExactSeeds.reduces bounded as_written
end ExactSeeds.SlotBatch.Joined.Proof
