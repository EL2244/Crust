import RobustTables.Proof.After.Join
import RobustTables.Proof.After.Tables
import RobustTables.Proof.After.Counts
import RobustTables.Proof.After.Moves.Small
import RobustTables.Proof.After.Moves.Call
import RobustTables.Proof.After.Moves.Dispute
import RobustTables.Proof.After.Moves.Showing
import RobustTables.Proof.Ahead.Pairs.Rear

/-! # After the message: the middle game is the low game around the translator -/
noncomputable section
namespace RobustTables
open After

theorem After.moves (out : Outcomes) : Moves := fun _ _ _ _ _ _ _ _ _ _ _ _ _ x fine => by
  rcases x with z | y | ⟨j, a⟩ | _ | y
  · exact matches_inl fine z
  · cases y with
    | hash => exact matches_hash fine _
    | ask => exact matches_ask fine _
    | masks => exact matches_masks fine _
    | pads => exact matches_pads fine _ _
    | probe => exact matches_probe fine _ _ _ _
    | call => exact matches_call out fine _ _
    | «show» => exact matches_show fine _ _ _ _
    | dispute => exact matches_dispute fine _ _ _ _ _
    | sign => exact matches_sign fine _ _ _
    | pair => exact matches_pair fine _ _ _ _ _
    | lanes => exact matches_lanes fine _ _ _ _ _
    | places => exact matches_places fine _ _ _ _
    | dismiss => exact matches_dismiss fine _ _
    | judge => exact matches_judge fine _ _
  · exact matches_commit out fine j a
  · exact matches_core fine
  · exact matches_reveal fine y

theorem afterStep : AfterStep := afterStep_of Pairs.keeps (After.moves Pairs.outcomes) fixes counts

end RobustTables
