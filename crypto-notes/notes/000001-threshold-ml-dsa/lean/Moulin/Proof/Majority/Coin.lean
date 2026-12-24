import Moulin.Engine.Reductions
import Moulin.Proof.Majority.Game
open Common
noncomputable section
namespace Moulin.Engine.Maj
open Classical Finset
open _root_.Common (ofCoins Two Near)
open _root_.Common (Layer Game Sends onBelow)
variable {G : Setup} {F : Face G} {α β : Type}

def Echo.pieces (t : Task G) : Echo → Finset (Party G) | four => t.new | two => t.old | _ => ∅
def Digest.under (d : Digest G) (e : Echo) : Digest G := if e = .four then d.near else d
abbrev Point := Piece × Piece
abbrev Opened (G : Setup) := List ((Party G × Echo × Digest G) × Piece)

inductive Act (F : Face G) | move (x : Move F) | oracle (p : Point)

def World.fix (w : World G) (d : Digest G) (g : Coin) : World G := { w with fours := (d.near, g) :: w.fours }
variable (K : After F α)
def beside {Q : Type} {R : Q → Type} (p : Prog K.Z K.V β) : Prog (Q ⊕ K.Z) (Two R K.V) β :=
  p.via fun z => call (Sum.inr z)

def Move.isOra (o : F.Q → Bool) : Move F → Bool | .base x => o x | _ => false
def Act.isOra (o : F.Q → Bool) : Act F → Bool | .move x => x.isOra o | .oracle _ => true
end Moulin.Engine.Maj
