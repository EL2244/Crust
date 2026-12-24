import Mathlib
/-! # What a signature from the two votes of a view cannot avoid: the counts behind Theorems 1 and 3

Our first lower bound says that if an opening of the first attempt is not bound to the block, a simulator that plays
the honest side from the public key alone, programs the oracles, runs the adversary once and does not read its coins
cannot answer many views: at least `aV` of `V` views count with chance at most `2^(-V D(a ‖ 1/J + δ)) + V (J - 1) ε / δ`,
where `ε` bounds a program that runs the simulator with one fork and finds a short vector in the kernel of `[Ā | t]`.
Its proof has three steps, each stated here for any states and chances.

* **Two answers give a kernel vector** (`TwoAnswers`): two answers on one commitment with two challenges. That the vector is
  short and not zero, and the public shift between two blocks' commitments, are left to the proof of Theorem 1 in `proofs/lower-bounds/two-votes.md`.
* **The count of one view** (`ForkCount`, `ForkMarkov`): let `p_j` be the chance that the view counts when the adversary
  shows block `j` of `J`. Copy the simulator's state and go on with two different blocks: both count with chance
  `∑_{j ≠ j'} p_j p_{j'} / (J (J - 1))`, which is at most `ε`. As `∑_{j ≠ j'} p_j p_{j'} ≥ S (S - 1)` for `S = ∑ p_j`,
  the sum `S` exceeds `1 + J δ` with chance at most `(J - 1) ε / δ`.
* **Many views** (`ViewsChernoff`, `ForkViews`): views whose chance to count, given all that went before, is at most `q`
  count `aV` times or more with chance at most `exp(-V D(a ‖ q))`, the relative entropy of two coins in nats. With the
  count of one view, the chance given the past is at most `1/J + δ + (J - 1) ε / δ`.

Also left to the proof there: that the chances `p_j` of a straight-line simulator and its forked run have the law these steps
take, which would need a class of simulators that this development does not model. `ForkViews` is weaker than Theorem 1 of that file: it asks that `ε` bound the
forked run given each history of counts, where the `ε` of the theorem bounds it
unconditionally, and it puts the bad event into the coin's chance, where the theorem adds `V (J - 1) ε / δ` outside the
exponent.

Theorem 3(a) is the same count over the `R` views that one nonce can answer (`NonceCount`). -/
open Finset
open scoped BigOperators
namespace Freshet.BoundsMore

/-! ## Two answers -/
section Answers
/-- **Two answers give a kernel vector.** If `A z = W + c t` and `A z' = W + c' t` for a linear map `A`, then
`A (z - z') - (c - c') t = 0`: the vector `(z - z', c' - c)` lies in the kernel of `[A | t]`, and it is not zero when
`c ≠ c'`. -/
def TwoAnswers : Prop := ∀ (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (A : M →ₗ[R] N) (W t : N) (z z' : M) (c c' : R),
    A z = W + c • t → A z' = W + c' • t → A (z - z') - (c - c') • t = 0
end Answers

/-! ## The count of one view -/
/-- **The forking count.** For chances `p_j ∈ [0, 1]` and `S = ∑ p_j`, `S (S - 1) ≤ ∑_{j ≠ j'} p_j p_{j'}`. -/
def ForkCount : Prop := ∀ (J : ℕ) (p : Fin J → ℝ), (∀ j, 0 ≤ p j ∧ p j ≤ 1) →
  (∑ j, p j) * (∑ j, p j - 1) ≤ ∑ j, ∑ j', if j = j' then 0 else p j * p j'

/-- The mean of `g` under weights `w`. -/
def mean {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (g : Ω → ℝ) : ℝ := ∑ ω, w ω * g ω

/-- **One view.** Let the simulator's state `ω` have weights `w`, and let `p ω j` be the chance that the view counts when
block `j` is shown. If two different blocks both count with mean chance at most `ε`, that is
`mean (∑_{j ≠ j'} p_j p_{j'}) ≤ J (J - 1) ε`, then `S > 1 + J δ` has weight at most `(J - 1) ε / δ`. -/
def ForkMarkov : Prop := ∀ (Ω : Type) [Fintype Ω] (J : ℕ) (w : Ω → ℝ) (p : Ω → Fin J → ℝ) (ε δ : ℝ),
  (∀ ω, 0 ≤ w ω) → (∀ ω j, 0 ≤ p ω j ∧ p ω j ≤ 1) → 0 < δ → 1 ≤ J →
  mean w (fun ω => ∑ j, ∑ j', if j = j' then 0 else p ω j * p ω j') ≤ J * (J - 1) * ε →
  mean w (fun ω => if 1 + J * δ < ∑ j, p ω j then 1 else 0) ≤ (J - 1) * ε / δ

/-! ## Many views -/
/-- The law of `V` bits drawn in turn, the next one with chance `r h` given the bits `h` so far. -/
noncomputable def seqLaw (r : List Bool → NNReal) (hr : ∀ h, r h ≤ 1) : ℕ → PMF (List Bool)
  | 0 => PMF.pure []
  | n + 1 => (seqLaw r hr n).bind fun h => (PMF.bernoulli (r h) (hr h)).map fun b => h ++ [b]

/-- The relative entropy of coins with chances `a` and `q`, in nats. -/
noncomputable def coinDiv (a q : ℝ) : ℝ := a * Real.log (a / q) + (1 - a) * Real.log ((1 - a) / (1 - q))

/-- **Chernoff for views in turn.** If each bit is one with chance at most `q` given those before, then at least `aV`
of `V` bits are one with chance at most `exp(-V D(a ‖ q))`, for `q < a < 1`. -/
def ViewsChernoff : Prop := ∀ (r : List Bool → NNReal) (hr : ∀ h, r h ≤ 1) (q a : ℝ) (V : ℕ),
  0 < q → q < a → a < 1 → (∀ h, (r h : ℝ) ≤ q) →
  ((seqLaw r hr V).toOuterMeasure {h | a * V ≤ (h.count true : ℝ)}).toReal ≤ Real.exp (-(V * coinDiv a q))

/-- **Theorem 1's count.** If at each view, whatever went before, the state of the simulator has weights `w h` and
chances `p h ω j` that meet `ForkMarkov`'s premise with `ε`, the view counts with chance at most
`1/J + δ + (J - 1) ε / δ` given the past; so, for `a` above that, at least `aV` views count with chance at most
`exp(-V D(a ‖ 1/J + δ + (J - 1) ε / δ))`. -/
def ForkViews : Prop := ∀ (Ω : Type) [Fintype Ω] (J : ℕ) (w : List Bool → Ω → ℝ) (p : List Bool → Ω → Fin J → ℝ)
  (ε δ a : ℝ) (V : ℕ) (r : List Bool → NNReal) (hr : ∀ h, r h ≤ 1),
  1 ≤ J → 0 < δ → (∀ h ω, 0 ≤ w h ω) → (∀ h, ∑ ω, w h ω = 1) → (∀ h ω j, 0 ≤ p h ω j ∧ p h ω j ≤ 1) →
  (∀ h, mean (w h) (fun ω => ∑ j, ∑ j', if j = j' then 0 else p h ω j * p h ω j') ≤ J * (J - 1) * ε) →
  (∀ h, (r h : ℝ) = mean (w h) (fun ω => (∑ j, p h ω j) / J)) →
  1 / J + δ + (J - 1) * ε / δ < a → a < 1 →
  ((seqLaw r hr V).toOuterMeasure {h | a * V ≤ (h.count true : ℝ)}).toReal ≤
    Real.exp (-(V * coinDiv a (1 / J + δ + (J - 1) * ε / δ)))

/-- **Theorem 3(a)'s count.** For one nonce and `R` views that it could answer, let `q ω i` be the chance that finalizing
view `i` from state `ω` answers on the nonce. If two views both answer with mean chance at most `ε` for each pair, a
view drawn uniformly is answered with mean chance at most `1/R + δ + (R - 1) ε / δ`: the states where `S = ∑ q_i`
exceeds `1 + R δ` weigh at most `(R - 1) ε / δ`. The sum over the nonces is left to the proof of Theorem 3(a) in `proofs/lower-bounds/two-votes.md`. -/
def NonceCount : Prop := ∀ (Ω : Type) [Fintype Ω] (R : ℕ) (w : Ω → ℝ) (q : Ω → Fin R → ℝ) (ε δ : ℝ),
  (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω i, 0 ≤ q ω i ∧ q ω i ≤ 1) → 0 < δ → 1 ≤ R →
  mean w (fun ω => ∑ i, ∑ i', if i = i' then 0 else q ω i * q ω i') ≤ R * (R - 1) * ε →
  mean w (fun ω => (∑ i, q ω i) / R) ≤ 1 / R + δ + (R - 1) * ε / δ

end Freshet.BoundsMore
