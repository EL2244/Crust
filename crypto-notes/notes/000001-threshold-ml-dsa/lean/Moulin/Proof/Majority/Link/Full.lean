import Moulin.Proof.Majority.Link.ComCoin
import Moulin.Proof.Majority.Link.FullSide
import MoulinUnaided.Whole.Commit.Check
open Moulin.Engine MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace Moulin.Proof.Real.Full
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task Piece)
open Moulin.Engine.Maj (Rules)
open MoulinUnaided.Whole.LatticeCommit (ComKeys sigma)
open Moulin.Engine.Maj.Full (Later Side)
open Moulin.Engine.Maj.Dig (ridOf)
open MoulinUnaided.Whole.PadLayer (Long)
open Moulin.Proof.Box (X)
variable {G : MoulinUnaided.Box.Setup}

abbrev Post (G : MoulinUnaided.Box.Setup) := ComKeys (eng G) × MoulinUnaided.Whole.CheckLayer.Log G × Notes G × MoulinUnaided.Whole.PadLayer.State G
abbrev Shown := (Msg × Option Long) × List ℕ
def call : Later (eng G) (Item G) → MoulinUnaided.Join.Ask G
  | .net r j x => .up ⟨.net r j x, trivial⟩ | .relay r j L => .up ⟨.relay r j L, trivial⟩ | .turn c x => .up ⟨.turn c x, trivial⟩
def shown : ∀ y, Reply (call (G := G) y) → Option Shown
  | .net .., r | .relay .., r | .turn .., r => r.1.1.map fun m => ((m, r.1.2), r.2)
def opening (σ : F) (l : List ℕ) : List ℕ := (sigma (coords σ)).list ++ l
def said : Shown → List ℕ | ((.opening σ, _), l) => opening σ l | (_, l) => l
def listed : Item G → MoulinUnaided.Box.Party G → List ℕ | .coms l, i => l.aux i | .opens l _, i => opening (l i) (l.aux i) | _, _ => []
def near (n : ℕ) : Item G → Item G
  | .sums d _ a => .sums d 0 a | .opened y _ => .opened y 0 | .coms _ => .coms ⟨0, fun _ => []⟩
  | .opens _ yq => .opens ⟨0, fun _ => []⟩ (if n = 6 then yq else 0) | x => x
def wave : Item G → Option (List ℕ × Bytes)
  | .request ts m => some ((ts.image fun i => 4 * i.1.val + i.2.val).sort (· ≤ ·), m) | _ => none
def len (t : Engine.Task (eng G)) : ℕ := match t.kind with | .make _ => 22 | .batch .. => 16 | .hand .. => 10
def written (ts : List (Engine.Task (eng G))) (r : ℕ) (L : MoulinUnaided.Box.Seen G) : Option StoredShare := ts[r]?.bind fun t => match t.kind, L with
  | .make ρ, [_, _, .opened y _, _, _, .opened ω _, .sums _ _ a] =>
    some ⟨r, (ts.take r).countP (·.kind matches .make _), ρ, rhoOf (omegaOf ω), reduced (teeOf y), 0, shifted a.1 0⟩
  | .hand _ _ no ρ, [_, _, _, _, _, _, .sums d _ a] =>
    some { recOf no with run := r, home := ρ, d := d, dq := shifted a.1 d.v.s.1 }
  | _, _ => none
def seats (z : Post G) (g : ℕ) : Finset (MoulinUnaided.Box.Party G) := z.2.2.2.w.1.runs[g]?.elim ∅ (·.parties)
def side (pk : Shared.Gauss.Key → Vec 6 Fq → Bytes) : Maj.Full.Side (MoulinUnaided.Whole.CheckLayer.face G) (Item G) Long (Vec 5 Fq) Long (Post G) where
  Shown := Shown
  free := Ask.isOra
  step := call
  shown := shown
  look := look
  seen v := (v.1.1.1, v.1.1.2.1)
  rid D i := .ofNat 256 (D.val / 256 ^ i.val)
  said := said
  padded s := s.1.2.isSome
  near := near
  wave := wave
  listed := listed
  len := len
  made ts r L := (written ts r L).elim 0 (invFun recOf)
  ring no := (recOf no).run
  key no := pk (recOf no).rho (recOf no).T
  regate P π z := let y := z.2.2.2.finalOn true P π; (y.1.getD fun _ => none, z.1, z.2.1, z.2.2.1, y.2)
  pads z g L := z.2.2.2.pads (seats z g, g, L)
  repad g L j π z := let y := z.2.2.2.sentOn (seats z g, g, L) j π; (((.quiet, y.1.2), []), z.1, z.2.1, z.2.2.1, y.2)

end Moulin.Proof.Real.Full
