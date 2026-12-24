import MoulinHelped.Model.Bytes.Wire
open MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.ByteMove.PkWit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open Common (Layer Game Nothing)
open Moulin.Engine (nth)
variable {G : Setup}

def packedOn (ρ : ℕ) (key : KeyInfo) : Task G := .batch (G.members ρ) key ⟨4, 2, 3, {1, 2, 3}⟩

def hubPiece (t : Task G) (j : Party G) (n : ℕ) (given : Bool → Party G → Vals) : Bytes :=
  (vectors t n).flatMap fun x => let g := gotAt t j n x; pack [(x.2.1, g.length)] fun y => given x.1 j (g.getD y 0)
def Placed : Prop := ∀ (G : Setup) (t : Task G) (j : Party G) (n : ℕ) (given : Bool → Party G → Vals) (b : Bool) (e : ℕ),
  placed t j n (hubPiece t j n given) b e =
    (if e ∈ gotAt t j n (b, false, gives t b n) then (given b j e).1 else 0,
     if b = true ∧ e ∈ gotAt t j n (true, true, if n = 2 then (count t true).2 else 0) then (given b j e).2 else 0)

def closes (l : Link G) : Bool := l.fields.any fun
  | .echo name _ to' .. => l.party ∉ to' ∧ (l.task.slots = 0 ∨ name = "locked") | .toCoordinator .. => l.attempts ≠ 0
  | .sum .. => if l.fast then l.n = l.start + 3 else if l.task.receivers = ∅ then l.n = 19 ∧ l.task.attempts ≠ 0 else l.party ∈ l.task.parties
  | _ => false

end MoulinHelped.ByteMove.PkWit
