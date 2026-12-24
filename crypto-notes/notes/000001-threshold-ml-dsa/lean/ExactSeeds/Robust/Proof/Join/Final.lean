import ExactSeeds.Robust.Proof.Join.Accounts
import ExactSeeds.Robust.Proof.Join.Hop
import ExactSeeds.Robust.Proof.Join.Clash
import ExactSeeds.Robust.Proof.Join.Guess
import ExactSeeds.Robust.Proof.Join.Miss
import ExactSeeds.Robust.Proof.Join.CountsPlay
import ExactSeeds.Robust.Proof.Join.CountsClerk
import ExactSeeds.Robust.Proof.Join.Relabel
import ExactSeeds.Robust.Proof.Join.Tidy
import ExactSeeds.Robust.Proof.Join.Engine
import ExactSeeds.Robust.Proof.Join.Rules
import ExactSeeds.Robust.Proof.Join.Usable
import ExactSeeds.Robust.Proof.Join.Points
import ExactSeeds.Robust.Proof.Join.Start
import ExactSeeds.Robust.Proof.Join.Batch
import ExactSeeds.Robust.Proof.Join.Item
import ExactSeeds.Robust.Proof.Join.Account
import ExactSeeds.Robust.Proof.Join.Run
import ExactSeeds.Robust.Proof.Join.Top
import ExactSeeds.Robust.Proof.Join.Size
/-! # The steps put together -/
namespace ExactSeeds.Robust.Join.Proof

theorem steps : Steps :=
  steps_of (stepStart_of joinRenamed usableStays marksStay tidyStays)
    (stepBatch_of (engineStep_of tidyStays) tidyStays rulesRenamed usableStays marksStay responseTrue)
    (stepItem_of rulesRenamed usableStays marksStay) (stepRun_of rulesRenamed pointsTrue responseTrue usableStays marksStay)
    (stepAccount_of usableStays marksStay)
theorem reduces : Reduces :=
  reduces_of hopAccounts toWatched clashRare guessRare noMiss playCounts relabel steps (stays_of tidyStays) starts once
theorem quietReduces : QuietReduces :=
  quietReduces_of toWatched clashRare guessRare noMiss playCounts relabel steps (stays_of tidyStays) starts
theorem unforgeable : Unforgeable := Top.unforgeable reduces quietReduces counted
theorem asWritten : AsWritten := Top.asWritten reduces quietReduces counted
theorem atDesign : AtDesign := Top.atDesign reduces quietReduces counted
end ExactSeeds.Robust.Join.Proof
