import Mathlib

/-! # The ranked pick: its rule and its mass identity

One shared nonce serves `J` challenges, and at most one of them is released. All `J` tests share one exponential `E`,
and a hidden rank `i` says which of the passing challenges is taken: the `i`-th in index order. The rank `i` has chance
`e^{τ_i}/Z`, where the `τ_i` are public caps and `Z = Σ_i e^{τ_i}`, and the height `V = e^{-E}` is then uniform on
`(0, e^{τ_i}]`. Challenge `k` passes at height `V` if `θ_k + E`, that is `θ_k - ln V`, lies in the set `𝒱(v_k)` that its
opened value `v_k` fixes, where `θ_k` is the log-ratio of rejection for challenge `k`.

The pick is close to ideal: challenge `k` is taken with chance at most `e^{θ_k} g(v_k)/Z`, where
`g(v) = ∫_{𝒱(v)} e^{-t} dt`, and the chances fall short of these by at most `Z⁻¹ Σ_i (e^{θ_(i)} - e^{τ_i})₊`, with
`θ_(i)` the `i`-th largest score. Over a nonce with mass function `φ`, the score is `θ_k(x) = ln φ(x + ν_k) - ln φ(x)`,
and the bound says that the released pair (challenge, response) has at most the ideal mass `φ(z) g(v_k)/Z`: the
response has the nonce's own distribution, whatever the challenge.

On shared values the rule is linear: with the shared bits `b_k` of the tests, `F_k = Σ_{j ≤ k} b_j - i + 2J(1 - b_k)` is
zero exactly when `k` is the `i`-th challenge that passes.

**Model.** Ideal arithmetic: scores, the exponential and the height are real numbers, and the height is uniform on its
interval. The opened values `v_k` are held fixed, so the sets `𝒱(v_k)` are parameters (`Masks` shows that uniform masks
make the opened values uniform and independent of the secrets). In proofs/ranked-pick.md `𝒱(v)` lies inside the window of the signing layer, and these claims need only
`𝒱(v) ⊆ [0, ∞)`. The caps are meant to fall, `τ₁ ≥ … ≥ τ_J`, but no claim needs it. Ranks are numbered from `0` here, so
rank `i` takes the `(i + 1)`-th passing challenge; the linear rule numbers ranks from `1`, as that file does, and
`RulePicks` relates the two. The nonce lives in any countable additive group, with any positive mass function; a discrete Gaussian nonce is one case. `Masks`
works over the field `ZMod P` of the shared values: the attempt
reads the opened values only through the sets `𝒱(v_k)`, and `Masks` says that these values are uniform whatever the
scores and the exponential are.

No claim here covers the step from one attempt to many (a Rényi step of finite order), numbers for the lost mass or for the caps, or the soundness of the zero tests. So nothing here
bounds a forger's chance. -/
noncomputable section
namespace Pick
open Classical MeasureTheory Finset Real
open Set (Ici Ioc)
open scoped ENNReal

/-- One attempt of the ranked pick, with the nonce and the opened values fixed. -/
structure Attempt (J : ℕ) where
  /-- The caps `τ_i`: rank `i` reaches heights up to `e^{τ_i}`. -/
  cap : Fin J → ℝ
  /-- The scores `θ_k`: the log-ratio of rejection of the response for challenge `k`. -/
  score : Fin J → ℝ
  /-- The set `𝒱(v_k)` fixed by the opened value of challenge `k`: it passes at exponential `E` if `θ_k + E` lies in it. -/
  accept : Fin J → Set ℝ

namespace Attempt
variable {J : ℕ} (a : Attempt J)

/-- The premises on the sets of the tests: each is measurable and lies in `[0, ∞)`. -/
def Ok : Prop := ∀ k, MeasurableSet (a.accept k) ∧ a.accept k ⊆ Ici 0

/-- `Z = Σ_i e^{τ_i}`. -/
def total : ℝ := ∑ i, exp (a.cap i)

/-- The challenges that pass at height `V = e^{-E}`: those `j` with `θ_j - ln V ∈ 𝒱(v_j)`. -/
def passes (V : ℝ) : Finset (Fin J) := univ.filter fun j => a.score j - log V ∈ a.accept j

/-- The place of challenge `k` at height `V`: how many of the challenges `0, …, k` pass. -/
def place (V : ℝ) (k : Fin J) : ℕ := ((a.passes V).filter (· ≤ k)).card

/-- Rank `i` picks challenge `k` at height `V` if `k` passes and is the `(i + 1)`-th challenge that passes. -/
def Picks (i : Fin J) (V : ℝ) (k : Fin J) : Prop := k ∈ a.passes V ∧ a.place V k = i.val + 1

/-- The uniform law on the interval `(0, h]`. -/
def uniformIoc (h : ℝ) : Measure ℝ := (ENNReal.ofReal h)⁻¹ • volume.restrict (Ioc 0 h)

/-- The joint law of the rank and the height: rank `i` with chance `e^{τ_i}/Z`, then the height uniform on
`(0, e^{τ_i}]`. -/
def rankLaw : Measure (Fin J × ℝ) :=
  ∑ i, ENNReal.ofReal (exp (a.cap i) / a.total) • (Measure.dirac i).prod (uniformIoc (exp (a.cap i)))

/-- The chance that challenge `k` is picked. -/
def mass (k : Fin J) : ℝ := a.rankLaw.real {p | a.Picks p.1 p.2 k}

/-- `g(v_k) = ∫_{𝒱(v_k)} e^{-t} dt`. -/
def weight (k : Fin J) : ℝ := ∫ t in a.accept k, exp (-t)

/-- The ideal chance that challenge `k` is picked: `e^{θ_k} g(v_k)/Z`. -/
def ideal (k : Fin J) : ℝ := exp (a.score k) * a.weight k / a.total

/-- The heights at which challenge `k` passes. -/
def passing (k : Fin J) : Set ℝ := {V | 0 < V ∧ k ∈ a.passes V}

/-- The heights at which challenge `k` passes and its rank reaches: `k` passes at some place `p ≥ 1`, and rank `p - 1`
reaches `V ≤ e^{τ_{p-1}}`. -/
def kept (k : Fin J) : Set ℝ := {V | 0 < V ∧ ∃ i : Fin J, a.Picks i V k ∧ V ≤ exp (a.cap i)}

end Attempt

/-- The `(i + 1)`-th largest of the values `θ`: the largest `t` that at least `i + 1` of them reach. -/
def kthLargest {J : ℕ} (θ : Fin J → ℝ) (i : Fin J) : ℝ := sSup {t | i.val + 1 ≤ (univ.filter fun j => t ≤ θ j).card}

/-- The lost mass `Z⁻¹ Σ_i (e^{θ_(i)} - e^{τ_i})₊`, with `θ_(i)` the `(i + 1)`-th largest score. -/
def Attempt.lost {J : ℕ} (a : Attempt J) : ℝ :=
  (∑ i, max 0 (exp (kthLargest a.score i) - exp (a.cap i))) / a.total

/-! ## The claims -/

/-- **The law is a probability.** With at least one challenge, ranks and heights have total chance one, so the chance
that no challenge is picked is one less the chances of the picks. -/
def IsLaw : Prop := ∀ (J : ℕ) (a : Attempt J), 0 < J → IsProbabilityMeasure a.rankLaw

/-- **The identity.** Challenge `k` is picked with chance `Z⁻¹` times the length of the heights at which it passes and
its rank reaches. -/
def Identity : Prop := ∀ (J : ℕ) (a : Attempt J), a.Ok → ∀ k, a.mass k = volume.real (a.kept k) / a.total

/-- **The full height.** Without the cap of its rank, challenge `k` passes on heights of length `e^{θ_k} g(v_k)`. -/
def FullHeight : Prop := ∀ (J : ℕ) (a : Attempt J), a.Ok → ∀ k,
  volume (a.passing k) = ENNReal.ofReal (exp (a.score k) * a.weight k)

/-- **The lost heights.** Heights at which a passing challenge's rank does not reach have total length at most
`Σ_i (e^{θ_(i)} - e^{τ_i})₊`: at place `i + 1` a height is lost only if `e^{τ_i} < V ≤ e^{θ_(i)}`, and each place is
held by one challenge at most. -/
def LostHeights : Prop := ∀ (J : ℕ) (a : Attempt J), a.Ok →
  ∑ k, volume.real (a.passing k \ a.kept k) ≤ ∑ i, max 0 (exp (kthLargest a.score i) - exp (a.cap i))

/-- **The mass identity.** Each challenge is picked with at most its ideal chance `e^{θ_k} g(v_k)/Z`, and the ideal
chances exceed the true ones by at most the lost mass `Z⁻¹ Σ_i (e^{θ_(i)} - e^{τ_i})₊`. -/
def MassIdentity : Prop := ∀ (J : ℕ) (a : Attempt J), a.Ok →
  (∀ k, a.mass k ≤ a.ideal k) ∧ ∑ k, (a.ideal k - a.mass k) ≤ a.lost

/-- **One order statistic by all scores.** `(e^{θ_(i)} - c)₊ ≤ (i + 1)⁻¹ Σ_j (e^{θ_j} - c)₊`, since `i + 1` scores reach
`θ_(i)`. Taking means, with scores of one law, gives the bound `Z⁻¹ Σ_i (J/(i + 1)) E(e^θ - e^{τ_i})₊` on the
mean lost mass; that step is not stated here. -/
def ByAll : Prop := ∀ (J : ℕ) (θ : Fin J → ℝ) (i : Fin J) (c : ℝ),
  max 0 (exp (kthLargest θ i) - c) ≤ (∑ j, max 0 (exp (θ j) - c)) / (i.val + 1)

/-! ## Over the nonce -/

/-- A nonce for the ranked pick: a countable additive group `X` with a positive mass function `φ` of total one, the shift
`ν_k` that challenge `k` gives the response, the caps and the sets of the tests. The response to challenge `k` on nonce
`x` is `x + ν_k`. -/
structure Nonce (J : ℕ) (X : Type) [AddCommGroup X] where
  /-- The mass function `φ` of the nonce. -/
  mass : X → ℝ
  /-- The shift `ν_k` of the response for challenge `k`. -/
  shift : Fin J → X
  /-- The caps `τ_i`. -/
  cap : Fin J → ℝ
  /-- The sets `𝒱(v_k)`. -/
  accept : Fin J → Set ℝ

namespace Nonce
variable {J : ℕ} {X : Type} [AddCommGroup X] (n : Nonce J X)

/-- The premises: `φ` is positive with total one, and each set is measurable and lies in `[0, ∞)`. -/
def Ok : Prop := (∀ x, 0 < n.mass x) ∧ HasSum n.mass 1 ∧ ∀ k, MeasurableSet (n.accept k) ∧ n.accept k ⊆ Ici 0

/-- The attempt on nonce `x`: the score of challenge `k` is `θ_k(x) = ln φ(x + ν_k) - ln φ(x)`. -/
def attempt (x : X) : Attempt J := ⟨n.cap, fun k => log (n.mass (x + n.shift k)) - log (n.mass x), n.accept⟩

/-- The true chance that challenge `k` is picked and the response is `z`. -/
def real (k : Fin J) (z : X) : ℝ := n.mass (z - n.shift k) * (n.attempt (z - n.shift k)).mass k

/-- The ideal chance: challenge `k` with chance `g(v_k)/Z`, and the response `z` with the nonce's own chance `φ(z)`. -/
def idealMass (k : Fin J) (z : X) : ℝ := n.mass z * (n.attempt z).weight k / (n.attempt z).total

/-- `δ₀`: the mean of the lost mass over the nonce. -/
def lostMean : ℝ := ∑' x, n.mass x * (n.attempt x).lost

end Nonce

/-- **The theorem of the ranked pick.** Over the nonce, each pair of challenge and response has at most its ideal
chance, and the ideal chances exceed the true ones by at most `δ₀`. -/
def OverNonce : Prop := ∀ (J : ℕ) (X : Type) [AddCommGroup X] [Countable X] (n : Nonce J X), n.Ok →
  (∀ k z, n.real k z ≤ n.idealMass k z) ∧
  ∑ k, ∑' z, (n.idealMass k z - n.real k z) ≤ n.lostMean

/-! ## The rule on shared values -/

/-- `F_k = Σ_{j ≤ k} b_j - i + 2J(1 - b_k)`, for the bits `b` of the tests and a rank `i` from `1` to `J`. -/
def rule {J : ℕ} (b : Fin J → ℤ) (i : ℤ) (k : Fin J) : ℤ :=
  (∑ j ∈ univ.filter (· ≤ k), b j) - i + 2 * J * (1 - b k)

/-- **The linear rule.** For bits `b_k ∈ {0, 1}` and a rank `i` from `1` to `J`, `F_k` is zero exactly when `b_k = 1`
and `k` is the `i`-th challenge with `b = 1`, so at most one `F_k` is zero. The same holds for `F_k` read modulo any
`P ≥ 3J`. -/
def LinearRule : Prop := ∀ (J : ℕ) (b : Fin J → ℤ) (i : ℤ), (∀ j, b j = 0 ∨ b j = 1) → 1 ≤ i → i ≤ J →
  (∀ k, rule b i k = 0 ↔ b k = 1 ∧ ∑ j ∈ univ.filter (· ≤ k), b j = i) ∧
  (∀ k k', rule b i k = 0 → rule b i k' = 0 → k = k') ∧
  (∀ P : ℕ, 3 * J ≤ P → ∀ k, ((rule b i k : ℤ) : ZMod P) = 0 ↔ rule b i k = 0)

/-- **The rule picks the ranked challenge.** With `b_j = 1` exactly for the challenges that pass at height `V`,
`F_k = 0` at rank `i + 1` exactly when rank `i` (numbered from `0`) picks `k`. -/
def RulePicks : Prop := ∀ (J : ℕ) (a : Attempt J) (V : ℝ) (i k : Fin J),
  rule (fun j => if j ∈ a.passes V then 1 else 0) (i.val + 1) k = 0 ↔ a.Picks i V k

/-- **Masks.** Opened values `v = x + r` with masks `r` uniform on `(ZMod P)^J` and independent of the secrets `x` are
uniform and independent of the secrets, whatever their law. -/
def Masks : Prop := ∀ (J P : ℕ) [NeZero P] (law : PMF (Fin J → ZMod P)),
  (law.bind fun x => (PMF.uniformOfFintype (Fin J → ZMod P)).map fun r => (x, x + r)) =
    law.bind fun x => (PMF.uniformOfFintype (Fin J → ZMod P)).map fun v => (x, v)

end Pick
