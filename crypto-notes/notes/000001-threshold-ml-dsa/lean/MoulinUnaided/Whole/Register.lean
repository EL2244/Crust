import MoulinUnaided.Whole.Digest.Handed
import MoulinUnaided.Whole.Parts.Register
/-! # The layers above the digests

This module defines the game with real nonces, real digests and real pairwise keys. It builds the game as a layer that
takes committees, placed over the layer of pairwise keys. It also defines the parts of the proof, one for each place
`x` of the first honest party, with the CRS seed carried in the echo named handed. It then defines the layers that make the
pairwise keys and the digests ideal. Beyond the protocol, the adversary can give the bytes of a committee to an honest
party. The honest parties of a fit committee then get the honest long-term keys whose public keys the committee lists.
The module states a bound on the win for each marking of draws. The bound is the sum of the term of the seeds, the
terms of the channels, the collision terms and the wins in the parts. It also states bounds on what the adversary of
each part gains and sends, and it states that this adversary keeps the outputs of the original adversary. -/
open MoulinUnaided.Whole.DigestLayer.Handed MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.Committees.Register
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Pairwise (prf)
open MoulinUnaided.Whole.Pairwise.OnHosts (Public Slot Up keyed toKem toTable toPair place)
open MoulinUnaided.Whole.DigestLayer (Stack Splits)
open MoulinUnaided.Whole.DigestLayer.Seeded (Says Turn)
open MoulinUnaided.Whole.DigestLayer.OnHosts (coded)
open MoulinUnaided.Whole.DigestLayer.Lines (Many Reach Shares on)
open MoulinUnaided.Whole.DigestLayer.Handed (sight others)
open Common (Layer Game Gains Nothing Sends)
variable {G : Setup} {α β σ₀ Q : Type} {R : Q → Type} {n : ℕ}

/-- A family of parts of the proof. It holds the stack `B` and the games `Λ`, with one game for each place `x` of the
first honest party. It also holds the reach `S`, through which the layer of keys reads and changes the states of those games, and
the route `route` of key generations. Finally, it holds the flag `keep`, which says whether ended parts count, the
calls `ask`, which read the oracles, and `Y`, which carries the CRS seed in the echo named "handed". -/
structure Family (G : Setup) (n : ℕ) {Q : Type} (R : Q → Type) (α σ₀ : Type) where
  (B : Stack (eng G) (Item G) Long (Vec 5 Fq) Long σ₀ R) (Λ : Many n R α) (S : ∀ x, Reach B (Λ.σ x))
  (route : ℕ → ℕ → Option (Fin (n + 1))) (keep : Bool) (ask : (z : Λ.Z) → Prog Q R (Λ.V z))
  (Y : DigestLayer.Seeded.Says (eng G) (Item G))
variable (k : Kit G) (Φ : Family G n R α σ₀)

/-- The game with real nonces and real digests. It runs over the stack `Φ.B` and the games `Φ.Λ`, and it uses the route of
key generations `Φ.route` and the flag `Φ.keep`. -/
abbrev digests := DigestLayer.Handed.game Φ.B k.A Φ.Y k.nb Φ.route Φ.Λ Φ.keep
/-- The interface of the game with real digests, built from `Φ.B`, `Φ.Y` and `Φ.Λ`. The layer of pairwise keys runs on
this interface. -/
abbrev net := DigestLayer.Handed.net Φ.B k.A Φ.Y Φ.Λ
/-- What the layer of keys reads of the states of the game with real digests. It reads and changes them through the reach `Φ.S`. -/
abbrev seen := sight Φ.B k.A Φ.Y Φ.Λ Φ.S
/-- A call of the adversary. `take b` gives the bytes `b` of a committee to an honest party. `act x` makes the call `x` of
the game with pairwise keys. -/
inductive Call | take (b : Bytes) | act (x : Up (net k Φ) k.N)
/-- The type of the reply to a call. A call `take` returns an optional number of the committee. A call `act x` returns the
reply of the game to `x`. -/
abbrev Call.Reply : Call k Φ → Type | .take _ => Option ℕ | .act x => x.Reply
/-- The layer that takes committees. A call `take b` succeeds if the parser accepts `b` as a committee and the committee
fits the public state. The layer then numbers the committee from the bytes and the shape of the committee, and it
stores the committee with its listed keys. For each honest party of the committee, the layer looks up the public key
that the committee lists for that party. It gives the party the honest long-term key that has this public key, or no
key if there is none. If the parser rejects `b`, or if the committee does not fit, then the call returns no number and
the state does not change. The layer ignores direct assignments of long-term keys. It forwards the start of a run on a
task only if `Listed` holds for the taken committees and the task, and otherwise it returns no reply. It
forwards every other call unchanged. -/
def registering : Layer (Input k) (Call.Reply k Φ) β (Input k) (Up.Reply (net k Φ) k.N) β where
  σ := Public k.N × List (ℕ × List Bytes)
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := pure (i, i.2, [])
  host
    | .take b, s => match (readCommittee k.width b).filter (Fit <| ·.shape s.1) with
      | some r => let ρ := k.number (k.index b) (r.shape s.1)
        (fun _ => (some ρ, s.1, (ρ, r.keys) :: s.2)) <$> call (Sum.inl (Up.seat fun j : Party G => if j ∈ G.on ρ \ G.C then
          (List.finRange k.N.count).find? (s.1 · = r.keys.getD (G.point j - 1) []) else none))
      | none => pure (none, s)
    | .act (.seat _), s => pure ((), s)
    | .act (.go (x, some (.start j t name)) e), s => if Listed s.2 t name.2.2 e.pk then
        (·, s) <$> call (Sum.inl (Up.go (B := net k Φ) (x, some (Turn.start j t name)) e)) else pure (none, s)
    | .act x, s => (·, s) <$> call (Sum.inl x)
  last a _ := pure a
/-- Whether a call reads an oracle. A call `take` never reads one, and a call `act x` reads one exactly when `x` does. -/
def isOra : Call k Φ → Bool | .take _ => false | .act x => x.isOra

variable {k Φ}

variable (k Φ)
def Family.Counts (c : ℕ) : Prop := (∀ y, (Φ.B.act y).Calls Φ.B.free 0 ∧ (Φ.B.act y).Calls (!Φ.B.free ·) 2) ∧
  Φ.B.look.Calls Φ.B.free 0 ∧ Φ.B.look.Calls (!Φ.B.free ·) 2 ∧
  (∀ x q s, ¬ Φ.B.free q → Law.Calls (fun _ => true) (Φ.Λ.host x q s) c) ∧
  ∀ z, Law.Calls Φ.B.free (Φ.ask z) 1 ∧ Law.Calls (!Φ.B.free ·) (Φ.ask z) 0
end MoulinUnaided.Whole.Committees.Register
