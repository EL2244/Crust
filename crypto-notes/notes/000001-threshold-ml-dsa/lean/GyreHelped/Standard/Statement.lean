import GyreHelped.Links.Statement.Places
import GyreHelped.Approved.Statement
import Gyre.Standard.Statement
/-! # Helped Gyre down to FIPS 204 as written

The bounds of `Links.Places.Unforgeable65` and `Approved.Unforgeable65` end in a forger of ML-DSA-65 on ideal draws with `t` given.
Here that term is replaced by `Gyre.Standard.forging`: a written forger of the standard's KeyGen_internal, hedged Sign_internal and
Verify_internal, with `t₁` alone in the key and at most `n + k` requests, beside the terms for derived keys and nonces and for the
`k` probes that find `t₀`. `Gyre.Standard` explains these terms, and `k = 2^38` is the value to quote. At `n = 2^67`
attempts the forger makes `2^67` requests, a repeated `rnd` costs `2^-122`, and there are `2^67` distinguishers of SHAKE256 for each key.
`X` holds any fixed functions in place of SHAKE in ML-DSA, and `b` bounds the standard's loops. The coin hash, `G` and the oracle of the
links stay random oracles. The verifier of the two games is that of the models, which accepts each decoded signature that
Verify_internal accepts (`Gyre.Standard.sound`). The time of the solver `S` is not counted. -/
noncomputable section
namespace GyreHelped.Standard
open Classical Finset Common Common.Channels Common.Regularity Fips204 GyreHelped.Engine GyreHelped.Links
open Gyre.Standard (forging Requests)
open scoped BigOperators

/-- **On real links.** -/
def OnLinks : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (κ : Capsule Key) (cap : Cap p) (X : Xof) (b : Bound)
    (𝒜 : Places.Adversary p lock κ) (count n Q Nn Qc QG Qb Rk k : ℕ) pre S, p.Ok → lock.ℓ * sl.d ≤ 3124 →
    Counted cap X.out (matrixOf X.G b) sl (Places.lift 𝒜) Q Nn Qc QG Qb Rk → 6 ≤ b.tries → b.ball ≤ 256 →
  let H := X.out
  let x := matrixOf X.G b
  let W : World := .plain H x
  let B₁ (g : ℕ) := Layer.toOnline H x p.T (Bare.toLayer H x lock p.Cs (Engine.Lazy.toBare H x sl g n (Places.simulator cap H x sl 𝒜)))
  let B₂ (g : ℕ) := Online.toWrapped H x (B₁ g)
  Kem.chance (net p lock).host false (Net.onKem cap.runs (Links.ends H x sl cap.n (HeldWins H x sl count n) (Places.lift 𝒜))) ≤
    ∑ g ∈ range count, (forging X b pre S k false (prep.toStock H x b.tries (B₂ g)) n +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H x true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H x false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H x b.tries (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (x rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk +
    terms (Places.onKem cap H x sl (Links.Lazy.wins H x sl count n) 𝒜) Q Nn ∧
  ∀ g, Requests X b pre S k (prep.toStock H x b.tries (B₂ g)) n
/-- **On ideal links, with approvals that name the signers.** -/
def AtApproval : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (X : Xof) (b : Bound)
    (𝒜 : Approved.Adversary p lock) (count n Qc QG Qb Rk k : ℕ) pre S, p.Ok → lock.ℓ * sl.d ≤ 3124 →
    Approved.Bounded 𝒜 Qc QG Qb Rk → 6 ≤ b.tries → b.ball ≤ 256 →
  let H := X.out
  let x := matrixOf X.G b
  let W : World := .plain H x
  let B₁ (g : ℕ) := Layer.toOnline H x p.T (Bare.toLayer H x lock p.Cs (Engine.Lazy.toBare H x sl g n (Approved.toEngine 𝒜)))
  let B₂ (g : ℕ) := Online.toWrapped H x (B₁ g)
  W.Pr (Approved.game H x sl count n 𝒜) ≤ ∑ g ∈ range count, (forging X b pre S k false (prep.toStock H x b.tries (B₂ g)) n +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H x true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H x false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H x b.tries (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (x rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk ∧
  ∀ g, Requests X b pre S k (prep.toStock H x b.tries (B₂ g)) n
end GyreHelped.Standard
