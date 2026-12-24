import ExactSeeds.SlotBatch.Proof.Joined.BesideTop
import ExactSeeds.SlotBatch.Proof.Joined.BesidePage
import ExactSeeds.SlotBatch.Proof.Joined.BesideReal
import ExactSeeds.SlotBatch.Proof.Joined.BesideRun
import ExactSeeds.SlotBatch.Proof.Joined.Final
/-! # Honest parties sign on a part of the batch, beside corrupt ones that follow the code -/
namespace ExactSeeds.SlotBatch.Joined.Proof

theorem signsPartBeside : SignsPartBeside :=
  Aside.signs_of_steps toWatched clashRare guessRare noMiss playCounts relabel marks (runs_of steps stays starts) stays
    Aside.realPasses Aside.pageLaw (Aside.runGood_of steps stays responseTrue pointsTrue)
end ExactSeeds.SlotBatch.Joined.Proof
