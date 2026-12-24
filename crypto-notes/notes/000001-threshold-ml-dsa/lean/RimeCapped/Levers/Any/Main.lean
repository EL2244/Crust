import RimeCapped.Levers.Statement
import RimeCapped.Levers.Proof.Any.Check.RestCheck
import RimeCapped.Levers.Proof.Any.Joint.Main
import RimeCapped.Levers.Proof.Any.Rejection.Top
import RimeCapped.Levers.Proof.Any.Early.Slots
import RimeCapped.Levers.Proof.Any.Front.All
import RimeCapped.Levers.Proof.Any.Embed.Embedding
import RimeCapped.Levers.Proof.Any.Copy.Measures
import RimeCapped.Levers.Proof.Any.End.EndStep
import RimeCapped.Levers.Proof.Any.Top.Join
import RimeCapped.Levers.Proof.Any.End.Hosts
import RimeCapped.Levers.Proof.Any.Embed.Continuous
import RimeCapped.Levers.Proof.Any.Rows.All
/-! # The top theorems on two counts with three levers, for any signer set -/
namespace RimeCapped.Levers.Any.Main
/-- The sampled check on rests, one rounding for a sum of nonces, and the slots of all holders on one noisy copy. -/
theorem vectors : RestCheck ∧ JointReading ∧ Slots := ⟨restCheck, jointReading, slots⟩
/-- Ideal rejection under a pick and the counts of all holders. -/
theorem rejection : Rejection := Any.rejection
/-- Commitments, views, files, tags, masks and the hash of the rank only put values in order. -/
theorem frontStep : FrontStep := Any.frontStep
/-- On grid pieces, the image of the hidden piece is hidden beside the estimates and the noisy copy. -/
theorem embedding : Embedding := embedding_of measures
/-- With a uniform image, a win solves SelfTargetMSIS. -/
theorem endStep : EndStep := Any.endStep
/-- The bound for the holders taken one attempt at a time. -/
theorem coreStep : CoreStep := coreStep_of restCheck rejection slots embedding endStep
/-- The reductions' calls of the hash are counted. -/
theorem hosts : Hosts ∧ HostsInside := ⟨Any.hosts, Any.hostsInside⟩
/-- Theorem 1 for any signer set. -/
theorem unforgeable : Unforgeable := unforgeable_of frontStep coreStep hosts.1
/-- Theorem 1 for any signer set from MLWE with continuous errors, on grid pieces. -/
theorem unforgeableContinuous : UnforgeableContinuous := unforgeableContinuous_of unforgeable embedding
/-- Rows 41 to 49 meet the premises, with the printed figures. -/
theorem rows : RowsFit ∧ Offers ∧ Widths ∧ Losses := ⟨Rows.rowsFit, Rows.offers_le, Rows.widths, Rows.losses⟩
/-- Theorem 1 for any signer set in numbers. -/
theorem figures : Figures := Rows.figures unforgeable
end RimeCapped.Levers.Any.Main
