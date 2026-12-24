import MoulinUnaided.Proof.Whole.Committees.Stay
import MoulinUnaided.Whole.Coins.Marking
import MoulinUnaided.Whole.Committee
/-! # Committees taken from adversarial bytes, above the digest layer
This module defines the layer that takes committees and the whole game. The whole game composes that layer with real
pairwise keys, real nonces and real digests. The games below, one for each place of the first honest party i_0, form a
family that is a parameter. The adversary writes all bytes of each committee at any time. A committee is taken once
the adversary gives its bytes to an honest party, the parser accepts them and the committee is fit. Its parties with
honest long-term keys are then honest. The module states two claims. The first claim holds under the premises on the
setup, the kit and the family, and for each marking of draws. It bounds the win of the whole game with seeded draws,
less the seed term of the draws, less the terms of the channels, and less three collision searches. The bound is the
sum of the wins in the games with ideal pairwise keys and ideal digests, one game for each place of i_0. The terms of
the channels leave out the pairwise keys that the coordinator draws itself between honest parties. No term accounts
for that price. The second claim assumes that each step makes at most c oracle calls. Under that premise it bounds the
oracle calls and messages of the adversary of each such game. It also states that this adversary keeps the outputs
that the original adversary keeps. -/
open MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.DigestLayer.OnHosts MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.Committees.OneWorld
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Pairwise (prf)
open MoulinUnaided.Whole.Pairwise.OnHosts (Public Slot Up keyed toKem toTable toPair place)
open MoulinUnaided.Whole.DigestLayer (Stack Turn Splits)
open MoulinUnaided.Whole.DigestLayer.OnHosts (coded)
open MoulinUnaided.Whole.DigestLayer.Lines (Many Reach Shares on)
open MoulinUnaided.Whole.DigestLayer.Lines.Stay (finds sight others)
open Common (Layer Game Gains Nothing Sends)
variable {G : Setup} {α β σ₀ Q : Type} {R : Q → Type} {n : ℕ}

/-- A family of games, one for each place of the first honest party i_0. It holds the stack `B`, the games `Λ`, the maps
`S` by which the layer of pairwise keys reads and changes each game's state, the map `route` from key generations to an optional
place, and the calls `ask` that read the oracles. -/
structure Family (G : Setup) (n : ℕ) {Q : Type} (R : Q → Type) (α σ₀ : Type) where
  (B : Stack (eng G) (Item G) Long (Vec 5 Fq) Long σ₀ R) (Λ : Many n R α) (S : ∀ x, Reach B (Λ.σ x))
  (route : ℕ → ℕ → Option (Fin (n + 1))) (ask : (z : Λ.Z) → Prog Q R (Λ.V z))
variable (k : Kit G) (Φ : Family G n R α σ₀)

abbrev digests := Lines.Stay.game Φ.B k.A k.nb Φ.route Φ.Λ
abbrev net := Lines.net (n := n) Φ.B k.A
abbrev seen := Lines.Stay.sight Φ.B k.A Φ.Λ Φ.S
abbrev linked := keyed k.N k.K ((n + 1) * k.nb) (through k) (digests k Φ) (seen k Φ)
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
    | .act (.go (x, .start j t name) e), s => if Listed s.2 t name.2.2 e.pk then
        (·, s) <$> call (Sum.inl (Up.go (B := net k Φ) (x, Turn.start j t name) e)) else pure (none, s)
    | .act x, s => (·, s) <$> call (Sum.inl x)
  last a _ := pure a
def game := (taking k Φ).comp (linked k Φ)
abbrev Player := Input k → Prog (Call k Φ) (Call.Reply k Φ) α
def isOra : Call k Φ → Bool | .take _ => false | .act x => x.isOra

abbrev toKeys := Pairwise.OnHosts.plain (α := α) k.N k.K ((n + 1) * k.nb) (through k) (net k Φ)
abbrev toLine (x : Fin (n + 1)) := others Φ.B k.A k.nb Φ.route Φ.Λ (drawn k) (·.pk) Φ.ask x
variable {k Φ} (A : Player k Φ)
def taken := (taking k Φ).run A
def keyless := (toKeys k Φ).run (taken A)
def hashless (x : Fin (n + 1)) := (toLine k Φ x).run (keyless A)
def forTable := (toTable k.N k.K ((n + 1) * k.nb) (through k) (digests k Φ) (seen k Φ)).run (taken A)
def forPair := (toPair k.N k.K ((n + 1) * k.nb) (through k) (digests k Φ) (seen k Φ)).run (taken A)
def links : ℝ := Fintype.card (Slot k.N) * k.K.fail +
  #{p : Slot k.N × Slot k.N | place p.1 < place p.2 ∧ p.1.1 = p.2.1} * k.K.clash +
  ∑ s : Slot k.N, k.K.cca ((toKem k.K ((n + 1) * k.nb) (through k) (digests k Φ) (seen k Φ) s).run (taken A)) +
  prf k.f (coded k.A (forTable A)) + prf k.f (coded k.A (forPair A)) + (n + 1) * k.nb / 2 ^ 256 + (n + 1) * k.nb ^ 2 / 2 ^ 512
def coll : ℝ := OnHosts.coll k.A (forTable A) + OnHosts.coll k.A (forPair A) +
  finds Φ.B k.A k.nb Φ.route Φ.Λ (drawn k) (·.pk) (keyless A)
def front (c : ℕ) (v : Gains) (M : ℕ) : Gains := v.under id (1024 * (M + 4) + 6 * c * (2 * M + 10))

variable (k Φ)
def Family.Ok : Prop := (∀ p, Splits (k.A p) Φ.B) ∧ (∀ x, ∃ Good view Has, (on Φ.B (Φ.S x)).Lawful (Φ.Λ.at x) Good view Has) ∧
  Shares Φ.B Φ.Λ Φ.ask
def Family.Counts (c : ℕ) : Prop := (∀ y, (Φ.B.act y).Calls Φ.B.free 0 ∧ (Φ.B.act y).Calls (!Φ.B.free ·) 2) ∧
  Φ.B.look.Calls Φ.B.free 0 ∧ Φ.B.look.Calls (!Φ.B.free ·) 2 ∧
  (∀ x q s, ¬ Φ.B.free q → Law.Calls (fun _ => true) (Φ.Λ.host x q s) c) ∧
  ∀ z, Law.Calls Φ.B.free (Φ.ask z) 1 ∧ Law.Calls (!Φ.B.free ·) (Φ.ask z) 0
def Each (p : ∀ {G : Setup} {α σ₀ Q : Type} {R : Q → Type} {n : ℕ} (k : Kit G), Family G n R α σ₀ → Prop) : Prop :=
  ∀ (G : Setup) (α σ₀ Q : Type) (R : Q → Type) n (k : Kit G) (Φ : Family G n R α σ₀), p k Φ
def Above : Prop := Each fun {G} _ _ _ _ _ k Φ => G.Ok → k.Fine → Φ.Ok k → ∀ A (ι L : Type) (d : Draws.Marking ι L (game k Φ)) g,
  (d.seeded g).chance A - Draws.seeds g (d.solver.run A) - links A - coll A ≤ ∑ x, (Φ.Λ.at x).chance (hashless A x)
def Fronts : Prop := Each fun k Φ => ∀ c, Φ.Counts c → ∀ A x,
  (∀ v M, v.Bounds (isOra k Φ) A → Sends (isOra k Φ) A M →
    (front c v M).Bounds Φ.B.free (hashless A x) ∧ Sends Φ.B.free (hashless A x) (12 * M + 60)) ∧
  ∀ P, (∀ i, Leaves P (A i)) → ∀ i, Leaves P (hashless A x i)
end MoulinUnaided.Whole.Committees.OneWorld
