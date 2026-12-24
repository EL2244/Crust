import LowerBounds.Joint.Statement.Transfer
import LowerBounds.Joint.Statement.Shares

/-!
# Short local pieces: a key-free proof has a large error at every pass rate

Statements only; `LowerBounds.Joint.Main` proves each claim.

Suppose that a proof simulates what a coalition sees of a pass with no key and no use of `t`. For short pieces of the nonce the
error of such a simulation is large, whatever rule decides the pass, and the pieces need not be independent.

The simulators read no part of the key. This fits a sharing such as Shamir's, whose shares tell a coalition nothing. A proof that
hands short key parts to the coalition hides only the honest part and lies outside; `LowerBounds.Reject` bounds that case, in
attempts. At the standard's width (`b = 0.0021`, `p = 0.196`, `T = 17`) the first claim gives `E/p ≥ 6.9·10⁻⁸` in squared Hellinger
distance and `E/(2p) ≥ 1.3·10⁻⁴` in `L¹` distance, and `E/p ≤ 2^(-64)` in squared Hellinger distance needs `ln(1/p)`, not `1/p`, above `4·10^12` (computed).
The response is seen over the integers, and `Tails` asks for a positive proxy, so a constant piece too must be given a positive one.

* `ClaimShortPieces`: all coalitions of `T - 1` signers, in squared Hellinger distance and in `L¹` distance.
* `ClaimOneCurious`: single parties, when the pieces are centred at points that do not depend on the key.
* `ClaimLongShift`, `ClaimSchur`: the premise on long shifts, from the moments of the key.
-/

noncomputable section
open Finset

namespace LowerBounds.Joint

/-- One attempt. The common data and the challenge are `c`, and the key `a` shifts the response by `shift c a`. An outcome `ω`
fixes the pieces. `before c a` is their distribution, and `pass c a` is its part on a pass. `σ k` is the deviation of the whole
nonce in coordinate `k`. Pieces are real vectors, so integer vectors are covered. -/
structure ShortRun (ι : Type) (D : ℕ) (C K Ω : Type) [Fintype C] [Fintype K] [Fintype Ω] where
  data : C → ℝ
  data_prob : IsProb data
  key : C → K → ℝ
  key_prob : ∀ c, IsProb (key c)
  shift : C → K → Fin D → ℝ
  piece : Ω → ι → Fin D → ℝ
  before : C → K → Ω → ℝ
  before_prob : ∀ c a, IsProb (before c a)
  pass : C → K → Ω → ℝ
  pass_nonneg : ∀ c a ω, 0 ≤ pass c a ω
  pass_le : ∀ c a ω, pass c a ω ≤ before c a ω
  σ : Fin D → ℝ
  σ_pos : ∀ k, 0 < σ k

/-- The squared Hellinger cost of two weights, not halved. -/
def costH (x y : ℝ) : ℝ := (√x - √y) ^ 2
/-- The `L¹` cost of two weights, twice their share of the total variation. -/
def costL (x y : ℝ) : ℝ := |x - y|

/-- Sub-Gaussian tails of `X` round `m`, with variance proxy `Q v` in the direction `v`. -/
def Tails {Ω : Type} [Fintype Ω] {D : ℕ} (w : Ω → ℝ) (X : Ω → Fin D → ℝ) (m : Fin D → ℝ) (Q : (Fin D → ℝ) → ℝ) : Prop :=
  ∀ v ≠ 0, 0 < Q v ∧ ∀ r, 0 ≤ r → pr w (fun ω => r < |(X ω - m) ⬝ᵥ v|) ≤ 2 * Real.exp (-r ^ 2 / (2 * Q v))

namespace ShortRun
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {C K Ω : Type} [Fintype C] [Fintype K] [Fintype Ω]
  (R : ShortRun ι D C K Ω)
/-- The response. -/
def resp (c : C) (a : K) (ω : Ω) : Fin D → ℝ := ∑ i, R.piece ω i + R.shift c a
/-- The chance of a pass. -/
def rate : ℝ := ∑ c, R.data c * ∑ a, R.key c a * ∑ ω, R.pass c a ω
/-- The variance of the whole nonce in the direction `v`. -/
def proxy (v : Fin D → ℝ) : ℝ := ∑ k, (R.σ k * v k) ^ 2
/-- For all data and keys, a second key drawn afresh moves the shift by at least `b / √2` deviations with chance `η`. -/
def Long (b η : ℝ) : Prop :=
  ∀ c a, η ≤ pr (R.key c) fun a' => b ^ 2 / 2 ≤ ∑ k, ((R.shift c a k - R.shift c a' k) / R.σ k) ^ 2
/-- What the coalition `S` sees of a pass: its pieces and the response. -/
def view (S : Finset ι) (c : C) (a : K) (ω : Ω) : (ι → Fin D → ℝ) × (Fin D → ℝ) :=
  (fun i => if i ∈ S then R.piece ω i else 0, R.resp c a ω)
/-- The mean error of a simulator for `S` that reads `c` and no key. It has coins `ω'` of weight `γ c ω'` and outputs `out c ω'`. -/
def err (cost : ℝ → ℝ → ℝ) (S : Finset ι) {Ω' : Type} [Fintype Ω'] (γ : C → Ω' → ℝ)
    (out : C → Ω' → (ι → Fin D → ℝ) × (Fin D → ℝ)) : ℝ :=
  ∑ c, R.data c * ∑ a, R.key c a *
    ∑ᶠ t, cost (pr (R.pass c a) fun ω => R.view S c a ω = t) (pr (γ c) fun ω' => out c ω' = t)
end ShortRun

/-- **All but one signer.** Let each piece have sub-Gaussian tails round a centre that may depend on the key, with proxies that
sum to at most that of the whole nonce. Let every coalition of `T - 1` have a key-free simulator with error at most `E`, put
`p` for the pass rate and `L = 1 + ln(2/p)`. Then `E / p ≥ (η/16) / (1 + 16 L / (T b²))` in squared Hellinger distance, and
`E / (2 p) ≥ (η/4) / √(1 + 48 L / (T b²))` in `L¹` distance. -/
def ClaimShortPieces : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {C K Ω Ω' : Type} [Fintype C] [Fintype K] [Fintype Ω] [Fintype Ω']
    (R : ShortRun ι D C K Ω) (m : C → K → ι → Fin D → ℝ) (Q : C → K → ι → (Fin D → ℝ) → ℝ) (γ : ι → C → Ω' → ℝ)
    (out : ι → C → Ω' → (ι → Fin D → ℝ) × (Fin D → ℝ)) (b η E : ℝ), 2 ≤ Fintype.card ι → 0 < b → 0 < R.rate →
    R.Long b η → (∀ c a i, Tails (R.before c a) (R.piece · i) (m c a i) (Q c a i)) →
    (∀ c a v, ∑ i, Q c a i v ≤ R.proxy v) → (∀ h c ω', 0 ≤ γ h c ω') →
    let κ := (1 + Real.log (2 / R.rate)) / (Fintype.card ι * b ^ 2)
    ((∀ h, R.err costH {h}ᶜ (γ h) (out h) ≤ E) → η / 16 / (1 + 16 * κ) * R.rate ≤ E) ∧
    ((∀ h, R.err costL {h}ᶜ (γ h) (out h) ≤ E) → η / 4 / √(1 + 48 * κ) * (2 * R.rate) ≤ E)

/-- **One curious party.** Let the pieces have tails round centres that do not depend on the key, with proxies at most `α i`
times that of the whole nonce, `∑ α ≤ 1`, and let their sum have the tails of the whole nonce. If every single party has a
key-free simulator with `L¹` error at most `E ≤ 1`, then `η p ≤ E + 4 (√T + 1) / b · E √(1 + ln(2/E))`. -/
def ClaimOneCurious : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {D : ℕ} {C K Ω Ω' : Type} [Fintype C] [Fintype K] [Fintype Ω]
    [Fintype Ω'] (R : ShortRun ι D C K Ω) (m : C → ι → Fin D → ℝ) (α : ι → ℝ) (γ : ι → C → Ω' → ℝ)
    (out : ι → C → Ω' → (ι → Fin D → ℝ) × (Fin D → ℝ)) (b η E : ℝ), 0 < b → 0 < E → E ≤ 1 → R.Long b η →
    (∀ i, 0 ≤ α i) → ∑ i, α i ≤ 1 →
    (∀ c a i, Tails (R.before c a) (R.piece · i) (m c i) fun v => α i * R.proxy v) →
    (∀ c a, Tails (R.before c a) (fun ω => ∑ i, R.piece ω i) (∑ i, m c i) R.proxy) →
    (∀ i c ω', 0 ≤ γ i c ω') → (∀ i, R.err costL {i} (γ i) (out i) ≤ E) →
    η * R.rate ≤ E + 4 * (√(Fintype.card ι) + 1) / b * E * √(1 + Real.log (2 / E))

/-- **Long shifts.** Let the coefficients of a key be independent, with first and third moments zero, deviations `ρ j` and
fourth moments at most `3 ρ⁴`. Let `B` be the matrix of the challenge in units of the nonce's deviations, `b²` the mean squared
length of its image, and `l` a bound on the squared norm of `B` scaled by `ρ`. Then from any fixed key a fresh one moves the shift
by `b / √2` with chance at least `1 / (1 + 8 l / b²)`. This is above 0.765 at `l ≤ 49 b² / 1280`, the case of ML-DSA-65. -/
def ClaimLongShift : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {A : J → Type} [∀ j, Fintype (A j)] (P : Inputs A) (val : ∀ j, A j → ℝ)
    (ρ : J → ℝ) {D : ℕ} (B : Fin D → J → ℝ) (a : J → ℝ) (b l : ℝ), 0 < b →
    (∀ j, ∑ x, P.p j x * val j x = 0 ∧ ∑ x, P.p j x * val j x ^ 2 = ρ j ^ 2 ∧ ∑ x, P.p j x * val j x ^ 3 = 0 ∧
      ∑ x, P.p j x * val j x ^ 4 ≤ 3 * ρ j ^ 4) →
    b ^ 2 = ∑ k, ∑ j, (B k j * ρ j) ^ 2 → (∀ y : Fin D → ℝ, ∑ j, (∑ k, B k j * ρ j * y k) ^ 2 ≤ l * ∑ k, y k ^ 2) →
    let long := pr P.wt fun a' => b ^ 2 / 2 ≤ ∑ k, (∑ j, B k j * (a j - val j (a' j))) ^ 2
    1 / (1 + 8 * l / b ^ 2) ≤ long ∧ (l ≤ 49 * b ^ 2 / 1280 → 0.765 ≤ long)

/-- **The norm of the challenge (Schur's test).** If the absolute values in each row and each column of `N` sum to at most `s`, then
`l = s²` serves in `ClaimLongShift`. A challenge has `τ` entries `±1` in each row and column of its block, so `s = τ ρ / σ` for the
block with the largest ratio, while `b²` is at least `1280 τ ρ² / σ²`. -/
def ClaimSchur : Prop :=
  ∀ {J : Type} [Fintype J] {D : ℕ} (N : Fin D → J → ℝ) (s : ℝ), (∀ k, ∑ j, |N k j| ≤ s) → (∀ j, ∑ k, |N k j| ≤ s) →
    0 ≤ s → ∀ y : Fin D → ℝ, ∑ j, (∑ k, N k j * y k) ^ 2 ≤ s ^ 2 * ∑ k, y k ^ 2

end LowerBounds.Joint
