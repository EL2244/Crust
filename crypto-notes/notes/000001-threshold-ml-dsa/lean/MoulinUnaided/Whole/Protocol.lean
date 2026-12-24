import MoulinUnaided.Whole.ProtocolBase
import MoulinUnaided.Whole.ProtocolView
/-! # The full game after the final check, on numbered tasks

This module defines the game after the final check on an interface with numbered tasks, where the entry drops the
second number of each task. It also defines the side and the stack that join this game to the rest of the system. The
game is ideal in nonces, digests and pairwise keys. The claims state that the stack is lawful under the conditions on
the setup and the rules, and they bound the calls that its steps make. -/
open Shared.Gauss MoulinUnaided.Whole.CheckKeys
noncomputable section
namespace MoulinUnaided.Whole.ProtocolLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Rules)
open MoulinUnaided.Whole.BaseView (Side)
open MoulinUnaided.Whole.SeedLayer (Taking)
open MoulinUnaided.Whole.PadLayer (Long)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type}

/-- The interface of the game for the setup `G`, in its form with numbered tasks. -/
abbrev face (G : Setup) := (CheckLayer.face G).numbered
/-- The game after the final check on the interface `face G`, built from `CheckKeys.bound pads last`. It changes only the
entry, which drops the second number of the task and then passes the entry on. -/
def bound (pads : Bool) (last : α → State G → Moulin.Proof.Box.X Bool) : Taking (face G) α := let K := CheckKeys.bound pads last
  ⟨K.σ, K.Z, K.V, K.ν, K.init, K.answer, fun v e => K.enter v { e with t := e.t.back }, K.last⟩
/-- The set S of parties of run `g` in the state `z`. It is empty when `z` holds no run `g`. -/
def parties (z : Post G) (g : ℕ) : Finset (Party G) := z.2.2.2.w.1.runs[g]?.elim ∅ (·.parties)
/-- The side of the stack for the key map `pk`. It copies the side of the full game except for three steps: the final
check, the pads, and the sending of a message. The last two of these take the set S of the run from the state, as
`parties` gives it. The sending step shows the party's padded field under the message `quiet`, with no digits. -/
def side (pk : Key → Vec 6 Fq → Bytes) : BaseView.Side (face G) (Item G) Long (Vec 5 Fq) Long (Post G) :=
  let S := BaseLayer.side (G := G) pk
  ⟨S.Shown, S.free, S.step, S.shown, S.look, S.seen, S.sid, S.said, S.padded, S.near, S.request, S.listed, S.len, S.made, S.ring, S.key,
    fun P π z => let y := z.2.2.2.finalOn true P π; (y.1.getD fun _ => none, z.1, z.2.1, z.2.2.1, y.2),
    fun z g L => z.2.2.2.pads (parties z g, g, L),
    fun g L j π z => let y := z.2.2.2.sentOn (parties z g, g, L) j π; (((.quiet, y.1.2), []), z.1, z.2.1, z.2.2.1, y.2)⟩
variable (D : Finset (Fin 256)) (last : α → State G → Moulin.Proof.Box.X Bool) (ρ : Rules (eng G)) (pk : Key → Vec 6 Fq → Bytes)
abbrev game := CrsLayer.entire D DigestLayer.sidOf (fun no => (recOf no).run) (bound true last) ρ
/-- The stack of the game after the final check with pads on. It joins `bound true last` with the side `side pk` over the
set `D`. -/
abbrev stack := ProtocolView.stack D (bound true last) (side pk)

def Lawful : Prop := ∀ (G : Setup) (α : Type) D (last : α → State G → Moulin.Proof.Box.X Bool) ρ pk, (eng G).Ok → ρ.Ok →
  ∃ Good view Has, (stack D last pk).Lawful (game D last ρ) Good view Has
def Counts : Prop := ∀ (G : Setup) (α : Type) D (last : α → State G → Moulin.Proof.Box.X Bool) pk, let B := stack D last pk
  (∀ y, (B.act y).Calls B.free 0 ∧ (B.act y).Calls (!B.free ·) 2) ∧ B.look.Calls B.free 0 ∧ B.look.Calls (!B.free ·) 2
end MoulinUnaided.Whole.ProtocolLayer
