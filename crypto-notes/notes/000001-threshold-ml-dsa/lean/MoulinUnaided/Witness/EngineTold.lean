import Moulin.Engine.Network
/-! # The public values of a batch, read from the coordinator's replies

A batch deals nothing and opens no toss in its program, so its public values follow from the common replies alone. A relay reads
the public part of each nonce from them. -/
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Moulin.Engine
variable {G : Setup} {β : Type}

/-- A program with no toss, on the replies to its rounds, oldest first. -/
def replayed : Rounds G β → Heard G → List (Body G) → Option β
  | .done b, _, _ => some b
  | .step _ say _ k, h, r :: l => let h' : Heard G := ⟨h.g, if say then r.y else h.y, r.vals⟩; replayed (k h') h' l
  | .step .., _, [] => none
/-- The public values after the replies `l`, oldest first. The third reply opens the cells. -/
def toldAfter (L : Layout G) : List (Body G) → Option (List Moulin.Fp)
  | _ :: _ :: r :: l => (replayed (program L r.cells 0) ⟨0, 0, []⟩ l).join.map (·.told)
  | _ => none
/-- The same from the replies of a digest, which stand newest first. -/
def toldBy (L : Layout G) (cs : List (Common G)) : Option (List Moulin.Fp) := toldAfter L (cs.reverse.map (·.body))
end MoulinUnaided.Engine.Witness
