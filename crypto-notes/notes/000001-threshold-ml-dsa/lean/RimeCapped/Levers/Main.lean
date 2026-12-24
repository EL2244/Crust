import RimeCapped.Levers.Statement
import RimeCapped.Levers.Proof.Prices.Prices
import RimeCapped.Levers.Proof.Readings.Main
import RimeCapped.Levers.Proof.Check.KeyCheck
import RimeCapped.Levers.Proof.Rejection.Top
import RimeCapped.Levers.Proof.Early.Slots
import RimeCapped.Levers.Proof.Front.All
import RimeCapped.Levers.Proof.Embed.Embedding
import RimeCapped.Levers.Proof.Copy.Measures
import RimeCapped.Levers.Proof.End.EndStep
import RimeCapped.Levers.Proof.Top.Join
import RimeCapped.Levers.Proof.End.Hosts
import RimeCapped.Levers.Proof.Embed.Continuous
import RimeCapped.Levers.Proof.Rows.All
import RimeCapped.Levers.Proof.Share.Main
/-! # The top theorems on two counts with three levers, for one signer set -/
namespace RimeCapped.Levers.Main
/-- Lemma 1 on vectors: narrowing, the prices of a flag and a release, readings, the key check and slots hold with a centred row. -/
theorem vectors : Narrowing ∧ Prices ∧ Readings ∧ KeyCheck ∧ Slots := ⟨narrowing, prices, readings, keyCheck, slots⟩
/-- Ideal rejection under a pick, for any file. -/
theorem rejection : Rejection := Levers.rejection
/-- Commitments, tokens, pads, files and the hash of the rank only put values in order. -/
theorem frontStep : FrontStep := Levers.frontStep
/-- On grid pieces, the image of the piece is hidden beside the noisy copy. -/
theorem embedding : Embedding := embedding_of measures
/-- With a uniform image, a win solves SelfTargetMSIS. -/
theorem endStep : EndStep := Levers.endStep
/-- The bound for the signer taken one attempt at a time. -/
theorem coreStep : CoreStep := coreStep_of keyCheck rejection slots embedding endStep
/-- The reductions' calls of the hash are counted. -/
theorem hosts : Hosts := Levers.hosts
/-- Theorem 1 for one signer set. -/
theorem unforgeable : Unforgeable := unforgeable_of frontStep coreStep hosts
/-- Theorem 1 from MLWE with continuous errors, on grid pieces. -/
theorem unforgeableContinuous : UnforgeableContinuous := unforgeableContinuous_of unforgeable embedding
/-- The share of fit challenges. -/
theorem fitShare : FitShare := Share.fitShare
/-- Rows 33 to 36 meet the premises, with the printed figures. -/
theorem rows : RowsFit ∧ Offers ∧ Losses := ⟨Rows.rowsFit, Rows.offers_le, Rows.losses⟩
/-- Theorem 1 in numbers. -/
theorem figures : Figures := Rows.figures unforgeable
end RimeCapped.Levers.Main
