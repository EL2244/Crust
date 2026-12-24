import RimeCapped.Statement
import RimeCapped.Proof.Prices.Narrowing
import RimeCapped.Proof.Prices.Prices
import RimeCapped.Proof.Readings.Main
import RimeCapped.Proof.Check.KeyCheck
import RimeCapped.Proof.Rejection.Top
import RimeCapped.Proof.Early.Slots
import RimeCapped.Proof.Front.All
import RimeCapped.Proof.Embed.Embedding
import RimeCapped.Proof.Copy.Measures
import RimeCapped.Proof.End.EndStep
import RimeCapped.Proof.Top.Join
import RimeCapped.Proof.End.Hosts
import RimeCapped.Proof.Embed.Continuous
import RimeCapped.Proof.Counts.Game
import RimeCapped.Proof.Counts.Keep
import RimeCapped.Statement.Counts
import RimeCapped.Proof.Rows.All
/-! # The top theorems on Rime under two counts -/
namespace RimeCapped.Main
/-- Lemma 1: a density that is narrowed in one direction sums to nearly the same over each coset. -/
theorem narrowing : Narrowing := RimeCapped.narrowing
/-- The price of a flag and of a release. -/
theorem prices : Prices := RimeCapped.prices
/-- Lemma 2: Gaussian rounding to two grids acts as a second nonce. -/
theorem readings : Readings := RimeCapped.readings
/-- Lemma 3: the sampled key check. -/
theorem keyCheck : KeyCheck := RimeCapped.keyCheck
/-- Lemma 4: ideal rejection under two counts. -/
theorem rejection : Rejection := RimeCapped.rejection
/-- Lemma 5: slots on one noisy copy of the piece. -/
theorem slots : Slots := RimeCapped.slots
/-- Commitments, tokens and pads only put values in order. -/
theorem frontStep : FrontStep := RimeCapped.frontStep
/-- On grid pieces, the image of the piece is hidden beside the noisy copy. -/
theorem embedding : Embedding := embedding_of RimeCapped.measures
/-- With a uniform image, a win solves SelfTargetMSIS. -/
theorem endStep : EndStep := RimeCapped.endStep
/-- The bound for the signer taken one attempt at a time. -/
theorem coreStep : CoreStep := coreStep_of keyCheck rejection slots embedding endStep
/-- The reductions' calls of the hash are counted. -/
theorem hosts : Hosts := RimeCapped.hosts
/-- Theorem 1, for an ideal key and a classical adversary. -/
theorem unforgeable : Unforgeable := unforgeable_of frontStep coreStep hosts
/-- On grid pieces, the term for the key is bounded by MLWE with continuous errors. -/
theorem continuousKey : ContinuousKey := continuousKey_of embedding
/-- Theorem 1 from MLWE with continuous errors, on grid pieces. -/
theorem unforgeableContinuous : UnforgeableContinuous := unforgeableContinuous_of unforgeable continuousKey
/-- The true books keep the premise on counts. -/
theorem booksKeep : BooksKeep := RimeCapped.booksKeep
/-- Counts on disk and counts by a clock pass only steps that the true books allow. -/
theorem waysKeep : WaysKeep := RimeCapped.waysKeep
/-- The program inside the distinguisher for grid pieces has counted calls. -/
theorem hostsInside : HostsInside := RimeCapped.hostsInside
/-- The eight rows meet the premises, with the printed figures. -/
theorem rows : RowsFit ∧ Offers ∧ Losses := ⟨Rows.rowsFit, Rows.offers, Rows.losses⟩
/-- Theorem 1 in numbers. -/
theorem figures : Figures := Rows.figures unforgeable
end RimeCapped.Main
