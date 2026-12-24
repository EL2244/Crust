import Moulin.Proof.Majority.Coin
import MoulinUnaided.Whole.Commit.Scheme
noncomputable section
namespace Moulin.Engine.Maj.Com
export MoulinUnaided.Whole.LatticeCommit (p ComKey Digits Bits Value com Opens digits piece sigma ComKeys Trap comKey comKeys read challenged face Keyed gap gaps fit Bound)
open Classical Finset
open _root_.Common (ofCoins Two Near)
open _root_.Common (Layer Game Sends Nothing onBelow)
variable {G : Setup} {F : Face G}

def number : Echo → Fin 2 | .four => 1 | _ => 0
def entry (e : Echo) (l : List ℕ) : List ℕ := (l.drop (if e = .four then l.length - 1792 else 0)).take 1792
def own (t : Task G) (j : Party G) (l : List ℕ) : List ℕ :=
  (if j ∈ t.old ∧ t.to.isSome then l.take 1792 else []) ++ if j ∈ t.new then l.drop 1792 else []
abbrev Pledge := Piece × Value × Bits
def opening (y : Piece × Bits) : List ℕ := (digits y.1.val).list ++ y.2.list
structure Notes (G : Setup) where
  (made : List (ℕ × List ℕ)) (kept : List ((ℕ × Fin 2) × Piece × Bits)) (sent : List ((Party G × Echo × Digest G) × List ℕ))
def Notes.opened (u : Notes G) : Opened G := u.sent.map fun y => (y.1, piece y.2)
abbrev Reply : Act F → Type | .move x => x.Reply × List ℕ | .oracle _ => Coin
variable (K : ComKeys G)
def Notes.Passes (u : Notes G) (e : Echo) (d : Digest G) (r : Common G) : Prop :=
  (∀ i ∈ e.pieces d.1 \ G.C, u.sent.lookup (i, e, d.under e) = some (r.aux i)) ∧
  ∀ i ∈ e.pieces d.1, ∃ x : Digits, (r.aux i).take 256 = x.list ∧
    Opens (K i) (entry e (d.2.getLast?.elim [] (·.aux i))) x ((r.aux i).drop 256)

end Moulin.Engine.Maj.Com
