import ExactSeeds.Joined.Proof.Top
import ExactSeeds.Joined.Proof.TopClaims
import ExactSeeds.Joined.Proof.Hop
import ExactSeeds.Joined.Proof.Clash
import ExactSeeds.Joined.Proof.Guess
import ExactSeeds.Joined.Proof.Miss
import ExactSeeds.Joined.Proof.CountsPlay
import ExactSeeds.Joined.Proof.CountsClerk
import ExactSeeds.Joined.Proof.Relabel
import ExactSeeds.Joined.Proof.Tidy
import ExactSeeds.Joined.Proof.Start
import ExactSeeds.Joined.Proof.Engine
import ExactSeeds.Joined.Proof.Batch
import ExactSeeds.Joined.Proof.Item
import ExactSeeds.Joined.Proof.Run
import ExactSeeds.Joined.Proof.Rules
import ExactSeeds.Joined.Proof.PointsResponse
import ExactSeeds.Joined.Proof.UsableHost
import ExactSeeds.Joined.Proof.UsableMarks
import ExactSeeds.Joined.Proof.UsableStarts
import ExactSeeds.Main
import ExactSeeds.Prep.Main
import ExactSeeds.Shares.Main
import SeedEngine.Main
import SeedEngine.Plain.Main
/-! # The steps put together -/
namespace ExactSeeds.Joined.Proof

theorem toWatched : ToWatched := toWatched_of SeedEngine.realizesSampled Prep.realizes Prep.prepares Prep.matched batch_forms
theorem stays : Stays := stays_of tidyStays
theorem steps : Steps :=
  steps_of (stepStart_of joinRenamed usableStays marksStay tidyStays)
    (stepBatch_of (engineStep_of tidyStays) tidyStays rulesRenamed usableStays marksStay responseTrue)
    (stepItem_of usableStays marksStay) (stepRun_of rulesRenamed pointsTrue responseTrue usableStays marksStay)
theorem reduces : Reduces := reduces_of toWatched clashRare guessRare noMiss playCounts relabel steps stays starts
theorem unforgeable : Unforgeable := unforgeable_of reduces counted Shares.unforgeable bounded online_asks
theorem asWritten : AsWritten := asWritten_of reduces counted Shares.reduces ExactSeeds.reduces bounded as_written
end ExactSeeds.Joined.Proof
