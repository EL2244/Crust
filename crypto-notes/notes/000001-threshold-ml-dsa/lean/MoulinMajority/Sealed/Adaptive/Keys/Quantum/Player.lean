import MoulinMajority.Sealed.Adaptive.Keys.Statement
import MoulinMajority.Adaptive.OnBytes.Quantum.Player
/-! # The adversary with all honest code, as a quantum player against the KEM

The box, its places and cells, and the code from calls of the KEM to calls of the box are those of `Adaptive/OnBytes/Quantum/Player`. The player runs the adversary once
under the code of `Keys/Solver`. A query of the PRF under secrets of the KEM is one query of the box. A query to any other oracle reads the state of the service, searches its
lists of fallen parties, shown draws and shown coins, and makes at most one call of a private random oracle. These oracles are the player's environment. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Superposed
open Classical Common Moulin.Proof
open MoulinMajority.Adaptive.OnBytes (RingCall)
open MoulinMajority.Adaptive.OnBytes.Superposed (box toBox)
open Moulin.Proof.Box (X)
variable {G : Setup} {α Z : Type} {W : Gear G}

/-- A quantum adversary against the scheme. -/
abbrev Foe (W : Gear G) (α : Type) := Quantum.Attacker (Start W) (Threshold.Move (layered W)) Threshold.Move.Reply α
/-- The calls that count: reads of the PRF under secrets of the KEM. -/
def kemRead : RingCall G ⊕ Z → Bool | .inl (.ask ..) | .inl (.mine ..) | .inl (.theirs ..) => true | _ => false
variable (fin : α → Seats W → X Bool)
/-- The private random oracles of the code above the KEM. -/
def side := Env.random (upper W fin).ν
/-- The adversary under this code. Each branch is cut, with the output false, where it would pass n classical calls that count. -/
def ringed (A : Foe W α) (n : ℕ) := (A.through (upper W fin)).trimmed kemRead false n
/-- The player: the adversary's registers, operations, slots and layers, with all honest code between them. -/
def player (k : OnBytes.Kit G) (A : Foe W α) (n : ℕ) : (box k).Player (upper W fin).V Bool := (ringed fin A n).inside (toBox k _)
end MoulinMajority.Adaptive.Sealed.Keys.Superposed
