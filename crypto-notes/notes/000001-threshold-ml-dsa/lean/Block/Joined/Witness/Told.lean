import Block.Engine.Statement.Network
/-! # The public values of a block, read from the coordinator's replies and the streams of toss 1

A block deals nothing and opens no toss in its program, so its public values follow from the common replies and the public signs. A
relay reads the coin and the public part of each nonce from them. -/
noncomputable section
namespace MoulinBlock.Engine.Witness
variable {G : Setup} {β : Type}

/-- A program with no toss, on the replies to its rounds, oldest first. -/
def replayed : Rounds G β → Heard G → List (Body G) → Option β
  | .done b, _, _ => some b
  | .step _ say _ k, h, r :: l => let h' : Heard G := ⟨h.g, if say then r.y else h.y, r.vals⟩; replayed (k h') h' l
  | .step .., _, [] => none
/-- The public values after the replies `cs` of a digest, which stand newest first, under the streams `y`. The third reply opens the
cells. -/
def toldBy (L : Layout G) (y : Signs) (cs : List (Common G)) : Option (List Moulin.Fp) := match cs.reverse.map (·.body) with
  | _ :: _ :: r :: l => (replayed (program L r.cells 0 y) ⟨0, 0, []⟩ l).join.map (·.told)
  | _ => none
end MoulinBlock.Engine.Witness
