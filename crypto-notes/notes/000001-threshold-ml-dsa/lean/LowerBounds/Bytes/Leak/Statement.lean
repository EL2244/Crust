import Common.MLDSA
import Mathlib
/-! # A short response with no rejection leaks

A signer answers `z = y + c u` and rejects nothing. If its message is short, `z` lies in a small set that the other parties
can name ahead. Then `z` has little entropy, and it must tell something about the key part `u`. The claims hold for one view
and one challenge. The mean over views and challenges follows by adding them up. Entropies are in nats.

The view holds neither `t` nor earlier signatures, and the leak is a quantity that a proof must pay for, not an attack.
Proofs that bound the joint leak of many responses, as by Hint-MLWE, lie outside, and so do the steps to Rényi or KL
divergence. -/
noncomputable section
namespace LowerBounds.Bytes.Leak
open Finsupp
variable {G U : Type}

/-- A distribution with finite support. -/
def IsDist (p : G →₀ ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ p.sum (fun _ r => r) = 1
/-- Shannon entropy. -/
def entropy (p : G →₀ ℝ) : ℝ := p.sum fun _ r => Real.negMulLog r
/-- The distribution of `f x y` for independent `x` and `y`. -/
def both {α β : Type} (f : α → β → G) (p : α →₀ ℝ) (q : β →₀ ℝ) : G →₀ ℝ :=
  p.sum fun x r => q.sum fun y s => single (f x y) (r * s)
/-- The distribution of the sum of independent draws, one from each entry of the list. -/
def sumOf [AddMonoid G] : List (G →₀ ℝ) → G →₀ ℝ
  | [] => single 0 1
  | p :: l => both (· + ·) p (sumOf l)

variable [AddCommGroup G] [AddCommGroup U]
/-- The response `z = y + c u`, for a nonce `y` from `μ` and an independent key part `u` from `χ`. -/
def response (c : U →+ G) (χ : U →₀ ℝ) (μ : G →₀ ℝ) : G →₀ ℝ := both (fun u y => y + c u) χ μ
/-- The mutual information of the key part and the response. -/
def leak (c : U →+ G) (χ : U →₀ ℝ) (μ : G →₀ ℝ) : ℝ :=
  entropy χ + entropy (response c χ μ) - entropy (both (fun u y => (u, y + c u)) χ μ)

/-- **The entropy of the response.** One attempt leaks at least `(h - H(z)) / ν`, where `h` is the entropy of a sum of `ν + 1` draws
of the key part. This form also serves messages whose length varies. -/
def ResponseEntropy : Prop :=
  ∀ (G U : Type) [AddCommGroup G] [AddCommGroup U] (c : U →+ G) (χ : U →₀ ℝ) (μ : G →₀ ℝ) (ν : ℕ),
    Function.Injective c → IsDist χ → IsDist μ →
    entropy (sumOf (List.replicate (ν + 1) χ)) - entropy (response c χ μ) ≤ ν * leak c χ μ

/-- **One challenge.** Let `c` be one to one, and let the response take at most `Ω` values. Then one attempt leaks at least
`(h - log Ω) / ν`, where `h` is the entropy of a sum of `ν + 1` draws of the key part. At `ν = 0` this says that the entropy of
the key part is at most `log Ω`. -/
def OneChallenge : Prop :=
  ∀ (G U : Type) [AddCommGroup G] [AddCommGroup U] (c : U →+ G) (χ : U →₀ ℝ) (μ : G →₀ ℝ) (Ω ν : ℕ),
    Function.Injective c → IsDist χ → IsDist μ → (response c χ μ).support.card ≤ Ω →
    entropy (sumOf (List.replicate (ν + 1) χ)) - Real.log Ω ≤ ν * leak c χ μ

/-- **Fresh challenges.** Let one nonce distribution meet the challenges `c₀` and those of the list `l`, and let the response
under `c₀` take at most `Ω` values. Then the leaks under the challenges of `l` add up to at least `h - log Ω`, where `h` is the
entropy of the sum of `c u` over all these challenges, for independent draws `u`. -/
def FreshChallenges : Prop :=
  ∀ (G U : Type) [AddCommGroup G] [AddCommGroup U] (c₀ : U →+ G) (l : List (U →+ G)) (χ : U →₀ ℝ) (μ : G →₀ ℝ) (Ω : ℕ),
    IsDist χ → IsDist μ → (response c₀ χ μ).support.card ≤ Ω →
    entropy (sumOf ((c₀ :: l).map fun c : U →+ G => χ.mapDomain c)) - Real.log Ω ≤ (l.map fun c => leak c χ μ).sum

/-- **At ML-DSA-65.** The response is `z = y + c s₁` over the integers, for any nonzero challenge `c` of the ring. -/
def AtMldsa : Prop :=
  ∀ (c : Fin 256 → ℤ) (times : Common.Vec 5 ℤ →+ Common.Vec 5 ℤ) (χ μ : Common.Vec 5 ℤ →₀ ℝ) (Ω ν : ℕ), c ≠ 0 →
    (∀ u, times u = Common.scale c u) → IsDist χ → IsDist μ → (response times χ μ).support.card ≤ Ω →
    entropy (sumOf (List.replicate (ν + 1) χ)) - Real.log Ω ≤ ν * leak times χ μ

end LowerBounds.Bytes.Leak
