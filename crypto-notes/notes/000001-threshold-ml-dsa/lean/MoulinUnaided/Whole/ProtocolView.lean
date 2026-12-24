import MoulinUnaided.Whole.Crs
import MoulinUnaided.Whole.ProtocolBaseView
/-! # The whole game below the digests: the stack

This module builds the stack of the whole game over a side `S`. The side works on the face `F` and on the state of the
game after the final check, and the calls of `F` and the engine's escrow matrices name no keys. Calls under the empty
seed or under a CRS seed are oracle calls. The stack reads the dealt vector encrypted to one receiver from the tags,
after it maps their tasks back. -/
open Common.Coin Moulin.Engine MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.ProtocolView
open Classical Finset MoulinUnaided.Whole.DigestLayer
open MoulinUnaided.Whole.BaseView (Side Later)
open MoulinUnaided.Whole.SeedLayer (Taking)
open MoulinUnaided.Whole.CrsLayer (upper marks Supply)
variable {G : Setup} {F : Face G} {It Pad Share Long σ α : Type}

variable (D : Finset (Fin 256)) (V : Taking F α) (S : Side F It Pad Share Long V.σ)
/-- An output of the stack. It is a round before the final check with what it deals to corrupt parties and its commitments or opening as a list of numbers,
the first messages after the final check, or a later message of the side `S`. -/
abbrev Out := ((Body G × (Party G → Dealt)) × List ℕ) ⊕ F.T ⊕ S.Shown
/-- The programs below the digests. They call the actions of `upper F` and receive replies of type `LatticeCommit.Reply`. -/
abbrev Below (F : Face G) := Prog (Act (upper F)) Reply
/-- Issues the action `x` of the interface `upper F` as one call. It returns the reply of that call. -/
def move (x : Move (upper F)) : Below F (x.Reply × List ℕ) := call (Act.move x)
/-- Turns the round seen in `y`, if there is one, into an output before the final check. The output keeps the list `y.2`. -/
def flown (y : Seen G × List ℕ) : Option (Out V S) := y.1.map fun b => .inl (b, y.2)
/-- Passes the step of the side `S` on `y` to the engine as one base call. It returns the message that `S.shown` reads
from the reply, as a later output, or none. -/
def later (y : Later G It) : Below F (Option (Out V S)) :=
  (fun r => (r.1.bind (S.shown y)).map (.inr ∘ .inr)) <$> move (.base (.inl (S.step y)))
/-- The state of the whole game. It holds the book on tosses and keys, the world of the runs before the final check, and
the state `V.σ` of the game after the final check. It also holds an optional supply over `D` and a written log. The
last component is `Unit`, so the proof's games add nothing to it. -/
abbrev St := (CrsLayer.Book G (ComKeys G) × World G × V.σ × Option (Supply D G) × CrsLayer.Written) × Unit
/-- The world of the runs before the final check, read from the state `z`. -/
abbrev world (z : St D V) : World G := z.1.2.1
/-- The state of the game after the final check, read from the state `z`. -/
abbrev post (z : St D V) : V.σ := z.1.2.2.1
/-- Replaces the state of the game after the final check in `z` by `k`. It keeps every other component of `z`. -/
abbrev put (z : St D V) (k : V.σ) : St D V := ((z.1.1, z.1.2.1, k, z.1.2.2.2), z.2)
/-- The world `w` with the task of each of its tags mapped back by `back`. All other fields stay the same. -/
def backed (w : World G) : World G := { w with tags := w.tags.map fun τ => { τ with dg := τ.dg.back } }
/-- The stack of the whole game over the state St D V, with outputs Out V S and no other actions. Starts and replies go to
the engine, and flown turns their replies into outputs. The call for the final check maps the session identifier
through S.sid. It returns the first messages after the final check when the engine gives them. Network, relay and turn
calls go through later, which passes the step of the side S to the engine as one base call. The view joins the view of
the engine with the view that S gives. The fields that redo the final check or the padding run S on the state after
the final check and store its new state. Most other fields come from S. The dealt vector that one party encrypts to one
receiver is read from the tag of the echo that opens toss 1 in the world given by backed. The vector is zero when there is no such tag. -/
abbrev stack : Stack G It Pad Share Long (St D V) (Reply (F := upper F)) where
  Out := Out V S
  Other := Empty
  free := marks S.free
  act
    | .start j t => flown V S <$> move (.start j t)
    | .reply c r held off => flown V S <$> move (.reply c r held off)
    | .gate c sid => (·.1.map (.inr ∘ .inl)) <$> move (.pass c (S.sid sid))
    | .net r j x => later V S (.net r j x)
    | .relay r j L => later V S (.relay r j L)
    | .turn c x => later V S (.turn c x)
    | .other e => e.elim
  look := do
    let l ← move .look; let v ← move (.base (.inl S.look))
    let y := v.1.elim (fun _ _ => [], []) S.seen
    pure ⟨l.1, y.1, y.2⟩
  said | .inl y => y.2 | .inr (.inl _) => [] | .inr (.inr s) => S.said s
  padded | .inr (.inr s) => S.padded s | _ => false
  near := S.near
  wave := S.request
  listed := S.listed
  len := S.len
  made := S.made
  ring := S.ring
  key := S.key
  sealed z d i j := ((backed (world D V z)).nearTag .one d i).elim 0 (·.dealing (some j))
  regate P π z := let y := S.refinal P π (post D V z); (.inr (.inl y.1), put D V z y.2)
  pads z := S.pads (post D V z)
  repad g L j π z := let y := S.repad g L j π (post D V z); (.inr (.inr y.1), put D V z y.2)
end MoulinUnaided.Whole.ProtocolView
