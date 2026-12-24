import Graupel.Turns.Crew.Proof.BoxTop
import Graupel.Turns.Crew.Proof.Costs
import Graupel.Turns.Crew.Proof.Counted
import Graupel.Turns.Crew.Proof.Directions
import Graupel.Turns.Crew.Proof.Filed
import Graupel.Turns.Crew.Proof.FollowAll
import Graupel.Turns.Crew.Proof.Held
import Graupel.Turns.Crew.Proof.Join
import Graupel.Turns.Crew.Proof.Keeps
import Graupel.Turns.Crew.Proof.MasksExit
import Graupel.Turns.Crew.Proof.Named
import Graupel.Turns.Crew.Proof.Never
import Graupel.Turns.Crew.Proof.OneSet
import Graupel.Turns.Crew.Proof.Openers
import Graupel.Turns.Crew.Proof.Placed
import Graupel.Turns.Crew.Proof.Random
/-! # The top theorems on Graupel by turns with unlock strings -/
namespace Graupel.Turns.Crew
theorem approvals : Approvals := approvals_of Sealed.near random_functions named masks openers never
theorem from_graupel : FromGraupel :=
  fromGraupel_of Sealed.near random_functions named masks openers counted (wraps_of keeps oneSet placed_le follows)
theorem unforgeable : Unforgeable := unforgeable_of from_graupel
theorem costs : Costs := costs_hold
theorem few_directions : Directions := directions_hold
theorem held_transfers : Held.Transfers := Held.transfers_hold
theorem held_unforgeable : Held.Unforgeable := Held.unforgeable_of unforgeable
theorem held_converse : Held.Converse := Held.converse_holds
theorem held_filed : Held.Filed := Held.filed_holds
theorem held_keeps : Held.Keeps := Held.keeps_hold
end Graupel.Turns.Crew
