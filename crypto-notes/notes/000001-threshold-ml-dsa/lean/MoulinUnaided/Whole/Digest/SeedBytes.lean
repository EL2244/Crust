import MoulinUnaided.Whole.Digest.Seeded
import MoulinUnaided.Whole.Protocol
/-! # The CRS seed in the echo of "handed", on the engine's side

This module fixes how the engine reads and writes the CRS seed. The CRS seed is the total of toss 2, taken as the sum
of the pieces of the set S of old parties and written as a list of digits. The reader takes this sum from the reply at
index 3 of a transcript, and the writer encodes a list of digits as a reply of kind `two`. The module adds no ideal
functionality; it only fixes this encoding and states the property `Said` about it. -/
noncomputable section
namespace MoulinUnaided.Whole.ProtocolLayer
open Classical Finset MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Piece Digest)
open MoulinUnaided.Whole.LatticeCommit (piece)
open MoulinUnaided.Whole.DigestLayer.Seeded (Says)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type}

/-- The digits of the piece `s`, as a list of natural numbers. -/
def word (s : Piece) : List ℕ := (LatticeCommit.digits s.val).list
/-- The reading and writing of the CRS seed for the setup `G`. The reader takes the reply at index 3 of a transcript `d`,
sums the pieces of its entries over the set S of old parties, and returns the digits of that sum. It uses 0 when no
such reply exists. The writer turns a list of digits `x` into a reply of kind `two` whose entry at place `i` is the
`i`-th digit of `x`, or 0 when `x` is too short. -/
def telling (G : Setup) : DigestLayer.Seeded.Says (eng G) (Item G) :=
  ⟨fun d => word (d.2[3]?.elim 0 fun r => ∑ i ∈ d.1.old, piece (r.aux i)), fun x => .two fun _ i => (x.getD i 0 : ℕ)⟩
def Said : Prop := ∀ G : Setup, (∀ (α : Type) D (last : α → State G → X Bool) pk, (telling G).Ok (stack D last pk)) ∧
  ∀ s s', (telling G).note (word s) = (telling G).note (word s') → s = s'
end MoulinUnaided.Whole.ProtocolLayer
