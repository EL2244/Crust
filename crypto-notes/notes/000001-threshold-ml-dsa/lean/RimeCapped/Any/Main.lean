import RimeCapped.Statement.Any.Continuous
import RimeCapped.Proof.Any.Check.RestCheck
import RimeCapped.Proof.Any.Joint.Main
import RimeCapped.Proof.Any.Rejection.Top
import RimeCapped.Proof.Any.Early.Slots
import RimeCapped.Proof.Any.Front.All
import RimeCapped.Proof.Any.Embed.Embedding
import RimeCapped.Proof.Any.Copy.Measures
import RimeCapped.Proof.Any.End.Closed
import RimeCapped.Proof.Any.Top.Join
import RimeCapped.Proof.Any.End.Hosts
import RimeCapped.Proof.Any.Embed.Continuous
import RimeCapped.Proof.Any.Rows.All
/-! # The top theorems on Rime under two counts for any signer set -/
namespace RimeCapped.Any.Main
/-- Lemma 1: the sampled check on rests. -/
theorem restCheck : RestCheck := Any.restCheck
/-- Lemma 2: one rounding for a sum of nonces. -/
theorem jointReading : JointReading := Any.jointReading
/-- Lemma 3: ideal rejection under the counts of all holders. -/
theorem rejection : Rejection := Any.rejection
/-- Lemma 4: the slots of all holders on one noisy copy of the hidden piece. -/
theorem slots : Slots := Any.slots
/-- Commitments, views, tags and masks only put values in order. -/
theorem frontStep : FrontStep := Any.frontStep
/-- On grid pieces, the image of the hidden piece is hidden beside the estimates and the noisy copy. -/
theorem embedding : Embedding := embedding_of Any.measures
/-- With a uniform image, a win solves SelfTargetMSIS. -/
theorem endStep : EndStep := Any.endStep
/-- The bound for the holders taken one attempt at a time. -/
theorem coreStep : CoreStep := coreStep_of restCheck rejection slots embedding endStep
/-- The reductions' calls of the hash are counted. -/
theorem hosts : Hosts := Any.hosts
/-- Theorem 1 for any signer set, for an ideal key and a classical adversary. -/
theorem unforgeable : Unforgeable := unforgeable_of frontStep coreStep hosts
/-- On grid pieces, the term for the key is bounded by MLWE with continuous errors. -/
theorem continuousKey : ContinuousKey := continuousKey_of embedding
/-- Theorem 1 for any signer set from MLWE with continuous errors, on grid pieces. -/
theorem unforgeableContinuous : UnforgeableContinuous := unforgeableContinuous_of unforgeable continuousKey
/-- The program inside the distinguisher for grid pieces has counted calls. -/
theorem hostsInside : HostsInside := Any.hostsInside
/-- The nineteen rows meet the premises, with the printed figures. -/
theorem rows : RowsFit ∧ Offers ∧ Widths ∧ Losses := ⟨Rows.rowsFit, Rows.offers, Rows.widths, Rows.losses⟩
/-- Theorem 1 for any signer set in numbers. -/
theorem figures : Figures := Rows.figures unforgeable
end RimeCapped.Any.Main
