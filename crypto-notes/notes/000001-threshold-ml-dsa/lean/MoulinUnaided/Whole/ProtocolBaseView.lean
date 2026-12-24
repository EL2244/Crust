import MoulinUnaided.Whole.Commit.Toss
import MoulinUnaided.Whole.Digest.Layer
/-! # The whole game below the digests: the stack over any game after the final check

This module places the stack over a game that combines three parts: the real lattice commitment on the tosses, the
engine, and an arbitrary game after the final check. A side says how the stack calls and reads that later game. The
lattice commitment is real, and the module fixes no particular game after the final check. The adversary makes no call
beyond a step of a party, a call of an oracle, and a look at the digests. -/
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.BaseView
open Classical Finset MoulinUnaided.Whole.DigestLayer
variable {G : Setup} {F : Face G} {It Pad Share Long σ α : Type}

/-- A step of a party after the final check. It takes one of three forms: `net`, `relay` or `turn`. -/
inductive Later (G : Setup) (It : Type)
  | net (r : ℕ) (j : Party G) (x : It) | relay (r : ℕ) (j : Party G) (L : List It) | turn (c : ℕ) (x : It)
/-- The replies after the final check, indexed by run and party. The second component gives, for each signing request, its
party, its run and its replies. -/
abbrev Sighted (G : Setup) (It : Type) := (ℕ → Party G → List It) × List (Party G × ℕ × List It)
/-- A side says how the stack calls and reads the game after the final check. `step` turns a step of a party into a query,
and `shown` reads from the reply what the party shows, if anything. `look` is the query that shows the digests, and
`seen` reads its reply. One further field maps a piece to the session identifier sid that is used at the final check.
The remaining fields are passed on to the stack. -/
structure Side (F : Face G) (It Pad Share Long σ : Type) where
  (Shown : Type) (free : F.Q → Bool) (step : Later G It → F.Q) (shown : ∀ y, F.R (step y) → Option Shown)
  (look : F.Q) (seen : F.R look → Sighted G It) (sid : Piece → F.W)
  (said : Shown → List ℕ) (padded : Shown → Bool) (near : ℕ → It → It) (request : It → Option (List ℕ × Bytes))
  (listed : It → Party G → List ℕ) (len : Moulin.Engine.Task G → ℕ) (made : List (Moulin.Engine.Task G) → ℕ → List It → ℕ) (ring : ℕ → ℕ) (key : ℕ → Bytes)
  (refinal : Finset (Party G) → Pairs G (Pad × Share) → σ → F.T × σ)
  (pads : σ → ℕ → List It → Option (Pairs G Long)) (repad : ℕ → List It → Party G → Pairs G Long → σ → Shown × σ)
variable (V : LatticeCommit.Keyed F α) (S : Side F It Pad Share Long V.K.σ)
abbrev Out := ((Body G × (Party G → Dealt)) × List ℕ) ⊕ F.T ⊕ S.Shown
abbrev Below (F : Face G) := Coin.Prog (Act (LatticeCommit.face F)) LatticeCommit.Reply
def move (x : Move (LatticeCommit.face F)) : Below F (x.Reply × List ℕ) := Coin.call (Act.move x)
def flown (y : Seen G × List ℕ) : Option (Out V S) := y.1.map fun b => .inl (b, y.2)
def later (y : Later G It) : Below F (Option (Out V S)) :=
  (fun r => (r.1.bind (S.shown y)).map (.inr ∘ .inr)) <$> move (.base (S.step y))
abbrev St := ((Crs G × LatticeCommit.ComKeys G) × LatticeCommit.Notes G × World G × V.K.σ) × Unit
abbrev world (z : St V) : World G := z.1.2.2.1
abbrev post (z : St V) : V.K.σ := z.1.2.2.2
abbrev put (z : St V) (k : V.K.σ) : St V := ((z.1.1, z.1.2.1, z.1.2.2.1, k), z.2)
abbrev stack : Stack G It Pad Share Long (St V) (LatticeCommit.Reply (F := LatticeCommit.face F)) where
  Out := Out V S
  Other := Empty
  free := Act.isOra (F := LatticeCommit.face F) S.free
  act
    | .start j t => flown V S <$> move (.start j t)
    | .reply c r held off => flown V S <$> move (.reply c r held off)
    | .gate c sid => (·.1.map (.inr ∘ .inl)) <$> move (.pass c (S.sid sid))
    | .net r j x => later V S (.net r j x)
    | .relay r j L => later V S (.relay r j L)
    | .turn c x => later V S (.turn c x)
    | .other e => e.elim
  look := do
    let l ← move .look; let v ← move (.base S.look)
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
  sealed z d i j := ((world V z).nearTag .one d i).elim 0 (·.dealing (some j))
  regate P π z := let y := S.refinal P π (post V z); (.inr (.inl y.1), put V z y.2)
  pads z := S.pads (post V z)
  repad g L j π z := let y := S.repad g L j π (post V z); (.inr (.inr y.1), put V z y.2)
end MoulinUnaided.Whole.BaseView
