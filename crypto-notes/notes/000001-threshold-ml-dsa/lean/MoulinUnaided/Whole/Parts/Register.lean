import MoulinUnaided.Proof.Whole.Committees.Ends
import MoulinUnaided.Whole.Committee
/-! # Taking committees above the digest layers

This module defines a security game in which the adversary writes the bytes of every committee and gives them to
honest parties at any time. A committee is taken when the committee parser accepts its bytes and the committee is fit.
Its parties with honest long-term keys are then honest, and the derivation of pairwise keys runs on the keys that it
lists. Below this layer stand the pairwise keys and the parts of the proof, one for each place of the first honest
party i_0, over a family of games that is a parameter. The first claim assumes that the setup, the kit and the family
meet their premises. It holds for each marking of draws. It bounds the win by the sum of the wins in those parts,
where pairwise keys and digests are ideal, plus a term for the seeds of the draws, a channel term and a collision
term. The second claim bounds what the adversary of each part gains and how many messages it sends, given the oracle
calls and messages of the adversary of the whole game. It also shows that this adversary keeps the outputs that the
adversary of the whole game keeps. -/
open MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.Committees
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Pairwise (prf)
open MoulinUnaided.Whole.Pairwise.OnHosts (Public Slot Up keyed toKem toTable toPair place)
open MoulinUnaided.Whole.DigestLayer (Stack Turn Splits)
open MoulinUnaided.Whole.DigestLayer.OnHosts (coded)
open MoulinUnaided.Whole.DigestLayer.Lines (Many Reach Shares on)
open MoulinUnaided.Whole.DigestLayer.Lines.Ends (sight others)
open Common (Layer Game Gains Nothing Sends)
variable {G : Setup} {α β σ₀ Q : Type} {R : Q → Type} {n : ℕ}

structure Family (G : Setup) (n : ℕ) {Q : Type} (R : Q → Type) (α σ₀ : Type) where
  (B : Stack (eng G) (Item G) Long (Vec 5 Fq) Long σ₀ R) (Λ : Many n R α) (S : ∀ x, Reach B (Λ.σ x))
  (route : ℕ → ℕ → Option (Fin (n + 1))) (keep : Bool) (ask : (z : Λ.Z) → Prog Q R (Λ.V z))
variable (k : Kit G) (Φ : Family G n R α σ₀)

abbrev digests := Lines.Ends.game Φ.B k.A k.nb Φ.route Φ.Λ Φ.keep
abbrev net := Lines.Ends.net Φ.B k.A Φ.Λ
abbrev seen := Lines.Ends.sight Φ.B k.A Φ.Λ Φ.S
abbrev linked := keyed k.N k.K ((n + 1) * k.nb) (through k) (digests k Φ) (seen k Φ)
/-- The input of the adversary: a pair of a value of type `Public k.N` and a unit, followed by a second value of type
`Public k.N`. The layer that takes committees passes this input unchanged from the game below to the adversary. It keeps the second
component to match the keys that a committee lists against the honest long-term keys. -/
abbrev Input := (Public k.N × Unit) × Public k.N
inductive Call | take (b : Bytes) | act (x : Up (net k Φ) k.N)
abbrev Call.Reply : Call k Φ → Type | .take _ => Option ℕ | .act x => x.Reply
def taking : Layer (Input k) (Call.Reply k Φ) β (Input k) (Up.Reply (net k Φ) k.N) β where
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
def game := (taking k Φ).comp (linked k Φ)
def isOra : Call k Φ → Bool | .take _ => false | .act x => x.isOra

abbrev toKeys := Pairwise.OnHosts.plain (α := α) k.N k.K ((n + 1) * k.nb) (through k) (net k Φ)
abbrev toLine (x : Fin (n + 1)) := others Φ.B k.A k.nb Φ.route Φ.Λ (drawn k) (·.pk) Φ.ask x
variable {k Φ}

variable (k Φ)
def Family.Counts (c : ℕ) : Prop := (∀ y, (Φ.B.act y).Calls Φ.B.free 0 ∧ (Φ.B.act y).Calls (!Φ.B.free ·) 2) ∧
  Φ.B.look.Calls Φ.B.free 0 ∧ Φ.B.look.Calls (!Φ.B.free ·) 2 ∧
  (∀ x q s, ¬ Φ.B.free q → Law.Calls (fun _ => true) (Φ.Λ.host x q s) c) ∧
  ∀ z, Law.Calls Φ.B.free (Φ.ask z) 1 ∧ Law.Calls (!Φ.B.free ·) (Φ.ask z) 0
end MoulinUnaided.Whole.Committees
