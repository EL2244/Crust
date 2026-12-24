import LowerBounds.Leak.Statement.Standard
/-! # From the messages of an open commitment to the whole key

`LowerBounds.Leak.Statement` counts values `y' + c s₂` over the integers. This file starts from what a session with an
open commitment sends modulo `q`: the commitment `w = A y + y'`, the challenge `c` and the response `z = y + c s₁`,
under a public `t = A s₁ + s₂`, low bits included. The attacker may hold a part of each nonce, as corrupt signers do, and an observer holds
the part 0. It forms `w + c t - A z`, removes its own part, averages, rounds and solves for `s₁`. The key may be wider
than a stock key, as a sum of the parties' pieces is. Each attempt is answered, and each challenge is drawn after its nonce.
Not modelled: a commitment with dropped bits, the partial responses that sum to `z`, and the hash that makes a challenge fresh. -/
noncomputable section
namespace LowerBounds.Leak.Open
open Classical Common
open scoped ENNReal NNReal

/-- What one session shows modulo `q`: commitment, challenge and response. -/
abbrev Messages := Vec 6 Fq × Poly × Vec 5 Fq

/-- The messages of a session under the key `s`, with the nonce `y` and the challenge `c`. -/
def messages (A : Mat) (s y : Pair) (c : Poly) : Messages := (image A y, c, modq (y.1 + scale c s.1))

/-- The challenge, with `w + c t - A z` less the attacker's own part of the second nonce, lifted to the integers. -/
def look (A : Mat) (t : Vec 6 Fq) (p : Pair × Messages) : Poly × Vec 6 ℤ :=
  (p.2.2.1, centred (p.2.1 + scale p.2.2.1 t - A.app p.2.2.2 - modq p.1.2))

/-- The attack, on the public `A` and `t`, the attacker's own parts of the nonces and the messages. -/
def recover (A : Mat) (t : Vec 6 Fq) (V : List (Pair × Messages)) : Pair :=
  let s2 := average 49 (V.map (look A t))
  (solve A t s2, s2)

/-- The attacker's view of a run: in each attempt the nonce is the sum of the hidden part `y` and its own part `own`. -/
def view {α : Type} (A : Mat) (s : Pair) (y own : α → Pair) (L : List (α × Poly)) : List (Pair × Messages) :=
  L.map fun p => (own p.1, messages A s (y p.1 + own p.1) p.2)

/-- **The whole key from the messages.** Take fair challenges, a matrix of full column rank, `s₁` of size at most
`(q - 1)/2`, `s₂` of size at most `S` and `B + 49 S ≤ (q - 1)/2`, so that the look does not wrap. Let the hidden part of the
second nonce have mean square at most `v` from each state. The attack returns `(s₁, s₂)`, but for the chance of the averaging bound and the chance that
the run is not regular. Nothing is asked of the first nonce or of the attacker's parts. -/
def Key : Prop :=
  ∀ (Q S B : ℕ) (v : ℝ≥0) (St α : Type) (P : Signer St α Poly) (st : St) (ν : PMF Poly) (y own : α → Pair) (A : Mat)
    (s : Pair), 0 < Q → 0 < v → Fair ν → Function.Injective A.app → size s.1 ≤ (q - 1) / 2 → size s.2 ≤ S →
    B + 49 * S ≤ (q - 1) / 2 → P.MeanSq (fun a => (y a).2) v →
    (P.run ν Q st).toOuterMeasure
      {L | recover A (image A s) (view A s y own L) ≠ s ∧ Regular 49 B (fun a => (y a).2) L}
      ≤ ENNReal.ofReal (bound 6 49 Q v S B)

/-- A signer whose hidden part is a fresh discrete Gaussian of widths `σ₁` and `σ₂`, beside parts of the attacker
that are drawn independently from `μ`. -/
def gaussian (σ1 σ2 : ℝ) (μ : PMF Pair) : Signer Unit (Pair × Pair) Poly :=
  ⟨fun _ => (gauss₂ σ1 σ2).bind fun y => μ.map fun o => ((y, o), ()), fun _ _ => ()⟩

/-- **At the sizes of ML-DSA-65.** Take a matrix of full column rank, challenges that SampleInBall makes from fresh uniform
bytes, and a key with parts of size at most `(q - 1)/2` and 128. If the hidden second nonce is a discrete Gaussian of width at
most 24,500, then `2^30` to `2^40` attempts give the whole key with chance at least 14/15. At a width of at most 5,943, which is
`24,500 / √17` rounded up, one piece of 17, `2^26` to `2^40` attempts do. No event of the run is left out. -/
def Key65 : Prop :=
  ∀ (Q : ℕ) (σ1 σ2 : ℝ) (μ : PMF Pair) (A : Mat) (s : Pair), 0 < σ2 →
    (σ2 ≤ 24500 ∧ 2 ^ 30 ≤ Q ∨ σ2 ≤ 5943 ∧ 2 ^ 26 ≤ Q) → Q ≤ 2 ^ 40 → Function.Injective A.app →
    size s.1 ≤ (q - 1) / 2 → size s.2 ≤ 128 →
    ((gaussian σ1 σ2 μ).run ballLaw Q ()).toOuterMeasure
      {L | recover A (image A s) (view A s Prod.fst Prod.snd L) ≠ s} ≤ 1 / 15

end LowerBounds.Leak.Open
