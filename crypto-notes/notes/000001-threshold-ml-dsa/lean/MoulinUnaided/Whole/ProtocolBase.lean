import MoulinUnaided.Whole.Commit.Check
import MoulinUnaided.Whole.ProtocolBaseView
/-! # The game after the final check, with real pads and the real lattice commitment

This module defines the side of the game after the final check, and the whole game with ideal nonces, digests and
pairwise keys. The side reads what a party shows, what the coordinator lists, what a new party reads after the final
check, and the length of each task. Three claims are stated here, and this module proves none of them. The first claim
is that the stack is lawful when the rules are valid. The second is that the start of a signing request determines its
item. The third is that the steps call no oracle and send at most two messages. Beyond what lower layers make ideal,
each stored share has a number. The map `recOf` with its inverse stands for a numbering that a plain program computes
on values that the coordinator names. The map `near` is a reading of the steps of a new party, and no claim tests it
against those steps. -/
open Shared.Gauss Moulin Moulin.Engine Moulin.Proof MoulinUnaided.Whole.BaseView MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace MoulinUnaided.Whole.BaseLayer
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task Rules Piece)
open MoulinUnaided.Whole.LatticeCommit (ComKeys sigma)
open MoulinUnaided.Whole.BaseView (Later Side)
open MoulinUnaided.Whole.DigestLayer (Codes Splits)
open MoulinUnaided.Whole.PadLayer (Long)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type}

/-- The state of the game after the final check. It holds the keys of the lattice commitment to check shares, a log, notes, and the state
of the pads. -/
abbrev Post (G : Box.Setup) := ComKeys (eng G) × CheckLayer.Log G × Notes G × PadLayer.State G
/-- A message, its padded field if it has one, and a list of natural numbers. -/
abbrev Shown := (Msg × Option Long) × List ℕ
/-- The call that the side makes for a step of the later game. A delivery on the network, a relay, and a turn each pass up
unchanged. -/
def call : Later (eng G) (Item G) → Join.Ask G
  | .net r j x => .up ⟨.net r j x, trivial⟩ | .relay r j L => .up ⟨.relay r j L, trivial⟩ | .turn c x => .up ⟨.turn c x, trivial⟩
/-- What a reply to a call shows. If the reply carries a message, it gives that message with its padded field and its list
of digits, and otherwise it gives nothing. -/
def shown : ∀ y, CheckLayer.Reply (call (G := G) y) → Option Shown
  | .net .., r | .relay .., r | .turn .., r => r.1.1.map fun m => ((m, r.1.2), r.2)
/-- An opening of the lattice commitment: the digits of the encoding of `σ`, followed by the bits `l`. -/
def opening (σ : F) (l : List ℕ) : List ℕ := (sigma (coords σ)).list ++ l
/-- The digits that a shown message carries. An opening gives the opening of `σ` followed by the bits `l`, and any other
message gives `l`. -/
def said : Shown → List ℕ | ((.opening σ, _), l) => opening σ l | (_, l) => l
/-- The digits that the item of the coordinator lists for party `i`. A list of commitments gives the entry of `i`, a list
of openings gives the opening of `i`, and any other item gives the empty list. -/
def listed : Item G → Box.Party G → List ℕ | .coms l, i => l.aux i | .opens l _, i => opening (l i) (l.aux i) | _, _ => []
/-- What a new party reads of reply number `n` after the reply to the echo of the final check, counted from 0. It sets the
second field of sums and of opened values to zero and empties the lists of commitments and openings. It keeps `yq` of
an opening only when `n` is 6. -/
def near (n : ℕ) : Item G → Item G
  | .sums d _ a => .sums d 0 a | .opened y _ => .opened y 0 | .coms _ => .coms ⟨0, fun _ => []⟩
  | .opens _ yq => .opens ⟨0, fun _ => []⟩ (if n = 6 then yq else 0) | x => x
/-- The start of a signing request read from an item. It gives the sorted codes 4a + b of the pairs (a, b) in `ts`, with
the message `m`, and other items give nothing. -/
def request : Item G → Option (List ℕ × Bytes)
  | .request ts m => some ((ts.image fun i => 4 * i.1.val + i.2.val).sort (· ≤ ·), m) | _ => none
/-- The length that the side assigns to task `t`. It is 21 for key generation, 15 for a batch, and 9 for resharing. -/
def len (t : Engine.Task (eng G)) : ℕ := match t.kind with | .make _ => 21 | .batch .. => 15 | .hand .. => 9
/-- The stored share that final check number `r` writes on the replies `L`, where `ts` lists the tasks that passed the
final check. For key generation it builds a new share from the home `ρ`, the late seed and the opened values in `L`,
and it counts the earlier key generations in `ts`. For resharing it updates the share `recOf no` with the run `r`, the
home `ρ`, and the values `d` and `dq` from the first reply, which `L` lists last. Any other task or shape of `L` gives nothing. -/
def written (ts : List (Engine.Task (eng G))) (r : ℕ) (L : Box.Seen G) : Option StoredShare := ts[r]?.bind fun t => match t.kind, L with
  | .make ρ, [_, _, .opened y _, _, _, .opened ω _, .sums _ _ a] =>
    some ⟨r, (ts.take r).countP (·.kind matches .make _), ρ, rhoOf (omegaOf ω), reduced (teeOf y), 0, shifted a.1 0⟩
  | .hand _ _ no ρ, [_, _, _, _, _, _, .sums d _ a] =>
    some { recOf no with run := r, home := ρ, d := d, dq := shifted a.1 d.v.s.1 }
  | _, _ => none
/-- The parties of run `g` in the pad state of `z`. It is the empty set if there is no run `g`. -/
def parties (z : Post G) (g : ℕ) : Finset (Box.Party G) := z.2.2.2.w.1.runs[g]?.elim ∅ (·.parties)
/-- The side of the game after the final check, with the key map `pk`. It passes each step up unchanged through `call`. It
reads what a party shows and what the coordinator lists. It reads the session identifier sid as the base-256 digit at
place `i` of `D`. It gives each stored share that the final check writes one fixed number through the inverse of
`recOf`, and it gives 0 when the final check writes no share. It builds the key of a stored share with `pk`. It runs
the final check and the pads on a state of type `Post`. -/
def side (pk : Key → Vec 6 Fq → Bytes) : BaseView.Side (CheckLayer.face G) (Item G) Long (Vec 5 Fq) Long (Post G) where
  Shown := Shown
  free := Ask.isOra
  step := call
  shown := shown
  look := look
  seen v := (v.1.1.1, v.1.1.2.1)
  sid D i := .ofNat 256 (D.val / 256 ^ i.val)
  said := said
  padded s := s.1.2.isSome
  near := near
  request := request
  listed := listed
  len := len
  made ts r L := (written ts r L).elim 0 (invFun recOf)
  ring no := (recOf no).run
  key no := pk (recOf no).rho (recOf no).T
  refinal P π z := let y := z.2.2.2.finalOn true P π; (y.1.getD fun _ => none, z.1, z.2.1, z.2.2.1, y.2)
  pads z g L := z.2.2.2.pads (parties z g, g, L)
  repad g L j π z := let y := z.2.2.2.sentOn (parties z g, g, L) j π; (((.quiet, y.1.2), []), z.1, z.2.1, z.2.2.1, y.2)
variable (last : α → State G → Box.X Bool) (pk : Key → Vec 6 Fq → Bytes)
abbrev stack := BaseView.stack (CheckLayer.bound true last) (side pk)

def Waves : Prop := ∀ (G : Box.Setup) (x y : Item G), (request x).isSome → request x = request y → x = y
end MoulinUnaided.Whole.BaseLayer
