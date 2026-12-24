import LowerBounds.Leak.Open.Statement
/-! # The counts for keys of any size

The round counts of `LowerBounds.Leak` take a key of the standard's size, and `Open.Key65` an `s₂` of size at most 128. A key
that is summed from the parties' pieces is wider. This file states the counts at ML-DSA-65 as functions of the size `S` of
the key. For open commitments the attacker may also hold a part of the key, as corrupt holders of additive pieces do, and
then `S` bounds the part that it misses. -/
noncomputable section
namespace LowerBounds.Leak.Wide
open Classical Common Open
open scoped ENNReal

/-- **Any nonces, any key.** A nonce that can give a valid signature under an `s₁` of size `S` has size at most
`2^19 + 49 S`. If a fraction `g` of the nonces is that short, then `2 (2^19 + 147 S + 1)² / g²` shown responses give `s₁`.
This is at most `2^40 / g²` up to `S = 1,477` and `2^41 / g²` up to `S = 3,566`. -/
def AnyNonce65 : Prop :=
  ∀ (Q S : ℕ) (g : ℝ) (St α : Type) (P : Signer St α Poly) (st : St) (ν : PMF Poly) (y : α → Vec 5 ℤ) (s : Vec 5 ℤ),
    0 < g → 2 * (2 ^ 19 + 147 * S + 1) ^ 2 ≤ Q * g ^ 2 → Fair ν → size s ≤ S →
    (P.run ν Q st).toOuterMeasure {L | clipped (2 ^ 19 + 98 * S + 1) S (shown y s L) ≠ s ∧ (∀ p ∈ L, p.2 ∈ Ball 49) ∧
        g * Q ≤ L.countP fun p => size (y p.1) ≤ 2 ^ 19 + 49 * S} ≤ 1 / 64

/-- One session as the attacker holds it, with its own part `o` of the key taken out of the response. -/
def less (o : Pair) (p : Pair × Messages) : Pair × Messages := (p.1, p.2.1, p.2.2.1, p.2.2.2 - modq (scale p.2.2.1 o.1))

/-- The attack of `Open` on the part of the key that the attacker misses, with its own part `o` added back. -/
def recoverWith (A : Mat) (t : Vec 6 Fq) (o : Pair) (V : List (Pair × Messages)) : Pair :=
  recover A (t - image A o) (V.map (less o)) + o

/-- **An open commitment, any key.** The setting is that of `Open.Key65`, under the key `s + o`, of which the attacker holds
`o` (an observer holds 0). Let `s₂` have size at most `S` and let the hidden second nonce be a discrete Gaussian of width at most
`w`. Then `2 (w + 64)² + 2 (10 S + 64)²` attempts give the whole key with chance at least 14/15. -/
def Key65 : Prop :=
  ∀ (Q S w : ℕ) (σ1 σ2 : ℝ) (μ : PMF Pair) (A : Mat) (s o : Pair), 0 < σ2 → σ2 ≤ w →
    2 * (w + 64) ^ 2 + 2 * (10 * S + 64) ^ 2 ≤ Q → Q ≤ 2 ^ 40 → 11 * w + 49 * S ≤ (q - 1) / 2 → Function.Injective A.app →
    size s.1 ≤ (q - 1) / 2 → size s.2 ≤ S →
    ((gaussian σ1 σ2 μ).run ballLaw Q ()).toOuterMeasure
      {L | recoverWith A (image A (s + o)) o (view A (s + o) Prod.fst Prod.snd L) ≠ s + o} ≤ 1 / 15

end LowerBounds.Leak.Wide
