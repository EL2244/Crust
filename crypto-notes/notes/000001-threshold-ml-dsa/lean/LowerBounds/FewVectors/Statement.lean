import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
/-! # Short sharings on few vectors

The model is the linear Gaussian one. Hidden Gaussian vectors are whitened, so that a linear function of them is a vector
of a space `E` of dimension `M`, whose norm is its deviation. Public parts are divided out before. The key is a vector, each
of `N` parties holds a subspace, and each set of `T` parties has parts that sum to the key. The *factor* `F` is the largest
mean squared length of the parts of a set, over the least squared distance of the key from what `T - 1` parties hold. A
joint test that rejects against whole parts pays about the root of `F` in its exponent (not proved here). Throughout,
`m = N - T + 1`, and `x` is the set of the `m` parties outside a coalition.

* `ClaimDesign` (over the reals): products of the parts with one vector for each `x`, and a Gram matrix for these vectors,
  give a sharing, with a count of its dimensions and the lengths of its parts.
* `ClaimEntropy`: if each party holds at most `d` dimensions, the vectors that the coalitions lack need room. This claim
  does not read the factor.
* `ClaimVectors`: a sharing of factor `F` has `M ≥ ((N + 1)/(m + 1))^(m/F)`, and meets the count by entropy at `q = m` with
  `m/F` in place of `c`.
* `ClaimCells`: so `F ≥ 3.5` and `2.8` at 17 of 25 on one and two vectors for a party, and `F ≥ 9` at 67 of 100 on one.

The three bounds hold over the real and the complex numbers.

**Where the bounds speak.** At a bounded factor, `M` grows exponentially when `m` and `T` grow in proportion to `N`. At small
sizes the power says little. At 17 of 25 it lies under the plain `M ≥ T` from `F = 3.1` on, and with `N d - m + 1` for `M` it
allows each `F ≥ 2.1` from `d = 3` on, which is under the least factor of all sharings, 2.21 (Theorem B1 of `proofs/rime-variants.md`; over the reals, by
`ClaimExact`, `ClaimFactor` and `Witness.attained` of `LowerBounds.Looks`).
On one vector, `LowerBounds.Joint.oneShare` gives more for the longest
part, 6.12 and 22.78.

**What lies outside.** The claims are linear algebra. That a space and a distance describe Gaussian vectors and what a
coalition learns is the model, and is not proved here. A dealer draws correlated real vectors at no cost, and the tables of
coefficients for each signer set are not counted. Parts sum to the key exactly, over the real or complex numbers, so
sharings modulo a prime, sums up to a small error, weights from a ring, integer coefficients and seeds are not covered. A
coalition has exactly `T - 1` members and sees its spaces once, with no response. No sharing of small factor on few vectors
is built: the known ones come from convex programs that are solved in floating point. For `q > m` no claim joins the
count by entropy to the factor, so the lower values of the factor that use the Johnson scheme are not proved here. -/
noncomputable section
namespace LowerBounds.FewVectors
open Finset Module Matrix

/-- The sets of `k` among `N` parties. -/
abbrev Sets (N k : ℕ) := {x : Finset (Fin N) // #x = k}

/-- A sharing of a key among `N` parties, in which each set of `T` holds parts that sum to the key. -/
structure Sharing (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (N T : ℕ) where
  /-- The key. -/
  key : E
  /-- What party `h` holds. -/
  held : Fin N → Submodule 𝕜 E
  /-- The part of party `h` in the set `S`. -/
  part : Sets N T → Fin N → E
  part_held : ∀ S, ∀ h ∈ S.1, part S h ∈ held h
  sum_part : ∀ S, ∑ h ∈ S.1, part S h = key

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {N T m q : ℕ}

namespace Sharing
variable (s : Sharing 𝕜 E N T)

/-- The least deviation that the key keeps against `T - 1` parties: its distance from the sum of their spaces. -/
def hidden : ℝ := ⨅ J : Sets N (T - 1), Metric.infDist s.key (⨆ j ∈ J.1, s.held j : Submodule 𝕜 E)

/-- The largest mean, over the members of a set, of the variance of a part. -/
def longest : ℝ := ⨆ S : Sets N T, (∑ h ∈ S.1, ‖s.part S h‖ ^ 2) / T

/-- The factor `F`. It has a meaning where `hidden` is positive. -/
def factor : ℝ := s.longest / s.hidden ^ 2

/-- The span of the parts of `h`. A party may hold more. -/
def span (h : Fin N) : Submodule 𝕜 E := Submodule.span 𝕜 {v | ∃ S : Sets N T, h ∈ S.1 ∧ s.part S h = v}

/-- Vectors `ψ_x` of length at most 1, each orthogonal to what the parties outside `x` hold, in the span of all that is held
and of one more vector `e`. The condition does not read the key. The case in view scales `hidden` to 1, divides the part of
the key that a coalition lacks by its squared length, and fills it up to length 1 along `e`, a new coordinate of a larger
space that holds the sharing. -/
def Lacks (e : E) (ψ : Sets N m → E) : Prop :=
  ∀ x, ‖ψ x‖ ≤ 1 ∧ (∀ j ∉ x.1, ψ x ∈ (s.held j)ᗮ) ∧ ψ x ∈ (⨆ h, s.held h) ⊔ 𝕜 ∙ e

/-- The sum `S` of the orthogonal projections on the parties' spaces. -/
def tests [FiniteDimensional 𝕜 E] : E →ₗ[𝕜] E := ∑ h, ((s.held h).starProjection : E →ₗ[𝕜] E)

end Sharing

/-- **Designing the products.** For each party `h` let `Φ h` be a space of real functions of `x` that vanish where `h ∉ x`.
For each set `S` let functions `p S h ∈ Φ h` sum to 1 over `h ∈ S`. Let `Γ` be positive semidefinite, with diagonal at most 1
and all `p S h` in its range, and let `G` be a generalised inverse of `Γ`, such as `Γ⁺` (on the range of `Γ` all give the same
form). Then some sharing hides a deviation of 1 or more, gives `h` at most `dim (Φ h)` vectors, has parts of squared
length `pᵀ G p`, and so has a factor of at most the largest mean of these over a set. -/
def ClaimDesign : Prop :=
  ∀ (N T m : ℕ) (Φ : Fin N → Submodule ℝ (Sets N m → ℝ)) (p : Sets N T → Fin N → Sets N m → ℝ)
    (Γ G : Matrix (Sets N m) (Sets N m) ℝ), 1 ≤ T → T ≤ N → m = N - T + 1 →
    (∀ h, ∀ f ∈ Φ h, ∀ x, h ∉ x.1 → f x = 0) →
    (∀ S, (∀ h ∈ S.1, p S h ∈ Φ h ∧ ∃ w, Γ *ᵥ w = p S h) ∧ ∑ h ∈ S.1, p S h = 1) →
    Γ.PosSemidef → (∀ x, Γ x x ≤ 1) → Γ * G * Γ = Γ →
    ∃ s : Sharing ℝ (EuclideanSpace ℝ (Sets N m)) N T, 1 ≤ s.hidden ∧ (∀ h, finrank ℝ (s.held h) ≤ finrank ℝ (Φ h)) ∧
      (∀ S, ∀ h ∈ S.1, ‖s.part S h‖ ^ 2 = p S h ⬝ᵥ G *ᵥ p S h) ∧
        s.factor ≤ ⨆ S : Sets N T, (∑ h ∈ S.1, p S h ⬝ᵥ G *ᵥ p S h) / T

/-- `κ` is the matrix of an orthogonal projection on functions of the `m`-subsets of `y`. The projection on the top eigenspace
of the Johnson scheme on these subsets is such a matrix, and so is the identity on them. -/
def Projects (y : Sets N q) (κ : Matrix (Sets N m) (Sets N m) 𝕜) : Prop :=
  κᴴ = κ ∧ κ * κ = κ ∧ ∀ x x', κ x x' ≠ 0 → x.1 ⊆ y.1

/-- The operator `σ = C(q, m)⁻¹ ∑ κ(x, x') ψ_x ψ_x'^*`. -/
def state (q : ℕ) (ψ : Sets N m → E) (κ : Matrix (Sets N m) (Sets N m) 𝕜) : E →ₗ[𝕜] E :=
  (q.choose m : 𝕜)⁻¹ • ∑ x, ∑ x', κ x x' • (InnerProductSpace.rankOne 𝕜 (ψ x) (ψ x') : E →ₗ[𝕜] E)

/-- The mean over the `q`-sets `y` of the trace of `A y`. The traces below are real. -/
def meanTrace (A : Sets N q → E →ₗ[𝕜] E) : ℝ := (∑ y, RCLike.re ((A y).trace 𝕜 E)) / N.choose q

/-- The lower side of the count: `π ε^(1 - c/q) (ε + q)^(c/q) ∏_{t < N - q} (N - t)/(N - t - c)`. -/
def room (N q : ℕ) (π c ε : ℝ) : ℝ :=
  π * ε ^ (1 - c / q) * (ε + q) ^ (c / q) * ∏ t ∈ range (N - q), ((N : ℝ) - t) / (N - t - c)

/-- **The count by entropy.** Let a sharing hide its key, and let each party hold at most `d` dimensions. (A sharing may be
cut down to the spans of its parts, so `d` may count these alone.) Take vectors `ψ_x` that the coalitions lack, a size
`m ≤ q ≤ N` and a projection `κ y` for each `q`-set `y`, with its operator `σ_y`. Let `π` and `π c` be the means of `tr σ_y`
and `tr S σ_y`. If `π > 0`, then `c ≤ q`, so that each factor of `room` is positive, and
`N d + ε (N d - m + 2)` is at least `room` for each `ε > 0`. -/
def ClaimEntropy : Prop :=
  ∀ (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (N T m q d : ℕ)
    (s : Sharing 𝕜 E N T) (e : E) (ψ : Sets N m → E) (κ : Sets N q → Matrix (Sets N m) (Sets N m) 𝕜) (π c ε : ℝ),
    1 ≤ T → T ≤ N → m = N - T + 1 → m ≤ q → q ≤ N → 0 < s.hidden → (∀ h, finrank 𝕜 (s.held h) ≤ d) →
    s.Lacks e ψ → (∀ y, Projects y (κ y)) →
    π = meanTrace (fun y => state q ψ (κ y)) → π * c = meanTrace (fun y => s.tests * state q ψ (κ y)) → 0 < π → 0 < ε →
    c ≤ q ∧ room N q π c ε ≤ N * d + ε * (N * d - m + 2)

/-- **Few vectors.** A sharing of factor `F` that hides its key, on `M` hidden vectors, has `M ≥ ((N + 1)/(m + 1))^(m/F)`. If
the parts of each party span at most `d` dimensions, the same holds with `N d - m + 1` in place of `M`, and the count by
entropy holds at `q = m`, `π = 1` and `c = m/F ≤ m`. No new coordinate is needed here, since the part of the key that a
coalition lacks can be scaled to length 1. -/
def ClaimVectors : Prop :=
  ∀ (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (N T m : ℕ)
    (s : Sharing 𝕜 E N T), 1 ≤ T → T ≤ N → m = N - T + 1 → 0 < s.hidden →
    1 ≤ s.factor ∧ ((N + 1) / (m + 1) : ℝ) ^ (m / s.factor) ≤ finrank 𝕜 E ∧
      ∀ d : ℕ, (∀ h, finrank 𝕜 (s.span h) ≤ d) → ((N + 1) / (m + 1) : ℝ) ^ (m / s.factor) ≤ N * d - m + 1 ∧
        ∀ ε > 0, room N m 1 (m / s.factor) ε ≤ N * d + ε * (N * d - m + 1)

/-- **One or two vectors.** At 17 of 25, a sharing that hides its key has a factor of at least 3.5 if the parts of each party
span one dimension, and of at least 2.8 if they span two. At 67 of 100 it has at least 9 on one dimension. -/
def ClaimCells : Prop :=
  ∀ (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E],
    (∀ s : Sharing 𝕜 E 25 17, 0 < s.hidden → ((∀ h, finrank 𝕜 (s.span h) ≤ 1) → 3.5 ≤ s.factor) ∧
      ((∀ h, finrank 𝕜 (s.span h) ≤ 2) → 2.8 ≤ s.factor)) ∧
    ∀ s : Sharing 𝕜 E 100 67, 0 < s.hidden → (∀ h, finrank 𝕜 (s.span h) ≤ 1) → 9 ≤ s.factor

end LowerBounds.FewVectors
