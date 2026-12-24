import MoulinMajority.Model.Bytes.Wire
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteMove.PkWit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing)
open Moulin.Engine (nth)
variable {G : Setup}

def packedOn (ρ : ℕ) (key : KeyInfo) : Task G := .batch (G.members ρ) key ⟨4, 2, 3⟩

def hubPiece (t : Task G) (j : Party G) (n : ℕ) (given : Bool → Party G → Vals) : Bytes :=
  (vectors t n).flatMap fun x => let g := gotAt t j n x; pack [(x.2.1, g.length)] fun y => given x.1 j (g.getD y 0)
def Placed : Prop := ∀ (G : Setup) (t : Task G) (j : Party G) (n : ℕ) (given : Bool → Party G → Vals) (b : Bool) (e : ℕ),
  placed t j n (hubPiece t j n given) b e =
    (if e ∈ gotAt t j n (b, false, gives t b n) then (given b j e).1 else 0,
     if b = true ∧ e ∈ gotAt t j n (true, true, if n = 2 then (count t true).2 else 0) then (given b j e).2 else 0)

def closes (l : Link G) : Bool := l.fields.any fun
  | .echo name _ to' .. => l.party ∉ to' ∧ (l.task.slots = 0 ∨ name = "locked") | .toCoordinator .. => l.attempts ≠ 0 | _ => false
/-- Up to the commit point of a packed batch, a link stays open after each message that a party sends, but for a helper's echo in round 18
(n counts from 0). Silence, a complaint, an abort and a failed reply close a link too, and lie outside this claim. -/
def Closes : Prop := ∀ (G : Setup) (l : Link G), l.task.slots ≠ 0 → l.attempts = 0 → ∀ c b, l.put c (.sent b) = do
  modify fun s => { s with links := s.links.set c { l with last := b, isOpen := ¬ (l.n = 17 ∧ l.party ∉ l.task.signers) } }
  l.message b

end MoulinMajority.ByteMove.PkWit
