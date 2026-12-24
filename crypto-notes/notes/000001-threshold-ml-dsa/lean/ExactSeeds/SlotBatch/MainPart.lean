import ExactSeeds.SlotBatch.Played
import ExactSeeds.SlotBatch.Proof.Joined.PartBeside
import ExactSeeds.SlotBatch.Proof.Joined.TurnsTop
import ExactSeeds.SlotBatch.Witness.PartWhole
/-! # The claims on honest runs within the cap on runs, on slots -/
namespace ExactSeeds.SlotBatch
open Joined.Witness

theorem signsPart : Joined.SignsPart := Joined.Proof.signsPart
theorem acceptedPart : Joined.AcceptedPart := Joined.Proof.acceptedPart
theorem releasesPart : Joined.ReleasesPart := Joined.Proof.releasesPart
theorem signsPartBeside : Joined.SignsPartBeside := Joined.Proof.signsPartBeside
theorem overCap : Joined.OverCap := Joined.Proof.overCap
theorem signsInTurn : Joined.SignsInTurn := Joined.Proof.signsInTurn
theorem canSignPart : Joined.CanSignPart := Part.canSignPart
theorem canSignPartBeside : Joined.CanSignPartBeside := Part.canSignPartBeside
theorem canSignInTurn : Joined.CanSignInTurn := Part.canSignInTurn_of signsInTurn
theorem keySignsPart : Joined.KeySignsPart := Part.keySignsPart_of signsInTurn
theorem wholeSignsPart : Joined.WholeSignsPart := Part.wholeSignsPart_of signsInTurn transfers
theorem wholeIssuesPart : Joined.WholeIssuesPart := Part.wholeIssuesPart_of signsInTurn transfers
end ExactSeeds.SlotBatch
