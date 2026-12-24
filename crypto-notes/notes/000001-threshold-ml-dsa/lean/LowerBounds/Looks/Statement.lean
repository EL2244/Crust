import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
/-! # Lower bounds on sharings under noisy looks

The model is the linear Gaussian one, on one coefficient. Secrets and noises are centred and jointly Gaussian, so they are
vectors of a real inner product space whose inner product is the covariance. Each set of `T` among `N` parties signs, and
each signer hides a value that lies in the view of every coalition of `T - 1` that holds it. The values need not sum to the
key. What they miss shows to each coalition under a fresh noise, which is a *look*. Throughout, `m = N - T + 1`, and
`n_U = C(N, T - 1)` counts the coalitions.

* `ClaimLooks`: if the key keeps a deviation `ρ`, each certificate bounds the mean variance of a value from below.
* `ClaimSpectrum`, `ClaimBest`, `ClaimExact` and `ClaimFactor`: the spaces of a certificate are all eigenspaces of the Johnson
  graph, one certificate reaches the number `𝓕` that bounds sharings whose sum is exact, and `𝓕` is 2.0465 at 13 of 19 and
  2.2103 at 17 of 25, rounded down. `LowerBounds.Looks.Least.ClaimAttained` shows that a sharing attains `𝓕`.
* `ClaimGroups`: the same bound for the rest of one class of keys on small groups, under a budget that copies and looks share.
  `ClaimCounts` ties its numbers to the windows and copies of the key, and `ClaimBudget` is a step of algebra from the budget
  of a count for each signer set.
* `ClaimTable` and `ClaimLone`: the lower values at 13 of 19 and 17 of 25.

Neither bound asks for `A ≥ 0`, since the negative of a certificate has the same value.

**What lies outside.** The claims are linear algebra. That a space and a distance describe Gaussian secrets and what a
coalition learns is the model, and so is the reading of a released signature as a look of some precision. Neither is proved
here, and no parameter of ML-DSA enters. Weights are real and alike at each coefficient. Exactly `T` parties sign, and larger
sets can go under the bounds: at `T = 2` and `N = 3`, let the key be a sum of three independent pieces of variance `ρ²`, and let each party lack one. If all
three sign, each hides half of each piece that it holds, a value of variance `ρ²/2`, while `𝓕` is at least 1. Each pair of a set and a signer has one value for
all releases.

The first bound is on the mean over all pairs, and it asks for looks on all sets, so it says nothing of one set or of a key
for a short list of sets. From `r = 1.4` on its values are lower values only: the best sharings in the witnesses lie 7 to 21%
over them. At `r = 10⁻⁶` and in `ClaimLone`, `Witness.attained` lies within 0.03%.

The claims on groups hold no key, view or look. Their budget is a premise on numbers, so they bind proofs under the budget
and not each key that keeps `ρ`. `Witness.keeps` shows that the budget suffices to keep `ρ`, for the key and views written there and
looks of variance at least `ρ² N_t / Λ_t` on each level with `e_t ≠ 0`. Nothing shows the converse.
The class has independent copies whose variances read the size of the set alone, and weights that read only `(z, j)`, at the
listed places. Weights at other places go under the values (`Witness.control_places`), and so do other sharings on groups
(computed outside Lean). A rest is read before its rounding.

No claim says how a coalition comes to its looks, so rules, processes and schedules are not covered. The figures on groups
take one count for each set, and releases that are spread otherwise over a level are not treated. Of the figures for many
looks only the one for all sharings is stated, and not those on groups or the bound on a miss. -/
noncomputable section
namespace LowerBounds.Looks
open Finset
open scoped BigOperators InnerProductSpace

/-- The sets of `k` among `N` parties. -/
abbrev Sets (N k : ℕ) := {J : Finset (Fin N) // #J = k}

/-- The levels `t`: how many members of a set of `T` a coalition of `T - 1` can miss. -/
def levels (N T : ℕ) : Finset ℕ := Icc 1 (min T (N - T + 1))

/-- The number `N_t` of sets of `T` on level `t`, for one coalition. -/
def sets (N T t : ℕ) : ℕ := (N - T + 1).choose t * (T - 1).choose (T - t)

/-- The value `A² - ∑ g_t² / Λ_t` of a vector `g`, where `A = ∑ g_t`. -/
def bound (N T : ℕ) (g Λ : ℕ → ℝ) : ℝ := (∑ t ∈ levels N T, g t) ^ 2 - ∑ t ∈ levels N T, g t ^ 2 / Λ t

/-! ## All sharings -/

/-- A key, the views, the values `x_{S,i}`, and the noise of all looks of `U` on `S`, added up to one look. Its precision
`π_{S,U}` is one over its variance. A noise may be 0, which shows the miss exactly. -/
structure Sharing (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N T : ℕ) where
  key : E
  view : Sets N (T - 1) → Submodule ℝ E
  value : Sets N T → Fin N → E
  noise : Sets N T → Sets N (T - 1) → E
  value_seen : ∀ S U, ∀ i ∈ S.1, i ∈ U.1 → value S i ∈ view U
  fresh_secrets : ∀ S U, ⟪noise S U, key⟫_ℝ = 0 ∧ noise S U ∈ (view U)ᗮ ∧ ∀ S', ∀ i ∈ S'.1, ⟪noise S U, value S' i⟫_ℝ = 0
  fresh_looks : ∀ S S' U, S ≠ S' → ⟪noise S U, noise S' U⟫_ℝ = 0

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N T : ℕ}

namespace Sharing
variable (X : Sharing E N T)

/-- The miss `d_S`. -/
def miss (S : Sets N T) : E := X.key - ∑ i ∈ S.1, X.value S i

/-- The key has a deviation of at least `ρ`, given the view and all looks of each coalition. -/
def Keeps (ρ : ℝ) : Prop :=
  ∀ U, ∀ w ∈ X.view U ⊔ Submodule.span ℝ (Set.range fun S => X.miss S + X.noise S U), ρ ≤ ‖X.key - w‖

/-- The mean variance of the noise over the pairs `(S, U)` of level `t`: one over the harmonic mean of the precisions. -/
def blur (t : ℕ) : ℝ := 𝔼 p ∈ {p : Sets N T × Sets N (T - 1) | #(p.1.1 \ p.2.1) = t}, ‖X.noise p.1 p.2‖ ^ 2

/-- The mean variance of a value over all pairs `(S, i)` with `i ∈ S`. -/
def mean : ℝ := 𝔼 p ∈ {p : Sets N T × Fin N | p.2 ∈ p.1.1}, ‖X.value p.1 p.2‖ ^ 2

end Sharing

/-- Vectors with one entry for each coalition. -/
abbrev Vec (N T : ℕ) := EuclideanSpace ℝ (Sets N (T - 1))

/-- The `j`-th eigenspace of the Johnson graph on the coalitions, which is the range of `P_j`. Two coalitions are neighbours if
they differ in one member, and the eigenvalue is `(T - 1 - j) (m - j) - j`. -/
def space (N T j : ℕ) : Submodule ℝ (Vec N T) :=
  Module.End.eigenspace (Matrix.toEuclideanLin (Matrix.of fun U U' : Sets N (T - 1) => if #(U.1 \ U'.1) = 1 then (1 : ℝ) else 0))
    (((T : ℝ) - 1 - j) * (N - T + 1 - j) - j)

/-- The numbers `j` of the eigenspaces. -/
def orders (N T : ℕ) : Finset ℕ := range (min (T - 1) (N - T + 1) + 1)

/-- The dimension `d_j`. -/
def dim (N j : ℕ) : ℝ := N.choose j - if j = 0 then 0 else N.choose (j - 1)

/-- Vectors `u_j` of length at most 1, one in each eigenspace. -/
def Certificate (N T : ℕ) (u : ℕ → Vec N T) : Prop := ∀ j ∈ orders N T, u j ∈ space N T j ∧ ‖u j‖ ≤ 1

/-- The number `g_t = ⟨y, b_t⟩` for a pair `(S, i)`. Here `y = ∑ √(d_j / n_U) u_j`, and `b_t` has the entry `1 / t` at the coalitions
of level `t` that miss `i`. -/
def gain (u : ℕ → Vec N T) (S : Sets N T) (i : Fin N) (t : ℕ) : ℝ :=
  ⟪∑ j ∈ orders N T, √(dim N j / N.choose (T - 1)) • u j,
    WithLp.toLp 2 fun U : Sets N (T - 1) => if i ∉ U.1 ∧ #(S.1 \ U.1) = t then 1 / (t : ℝ) else 0⟫_ℝ

/-- The vector `a` of the even split. -/
def even (S : Sets N T) (i : Fin N) : Vec N T := WithLp.toLp 2 fun U => if i ∉ U.1 then 1 / (#(S.1 \ U.1) : ℝ) else 0

/-- The number `𝓕(T, N) = (∑ √d_j ‖P_j a‖)² / n_U`, read at the pair `(S, i)`. -/
def factor (S : Sets N T) (i : Fin N) : ℝ :=
  (∑ j ∈ orders N T, √(dim N j) * ‖(space N T j).starProjection (even S i)‖) ^ 2 / N.choose (T - 1)

/-- **The eigenspaces** have the dimensions `d_j`, and together they fill the space. -/
def ClaimSpectrum : Prop :=
  ∀ N T : ℕ, 1 ≤ T → T ≤ N →
    (∀ j ∈ orders N T, Module.finrank ℝ (space N T j) = dim N j) ∧ ⨆ j ∈ orders N T, space N T j = ⊤

/-- **The bound under looks.** Let `π_t > 0` be at most the harmonic mean of the precisions on level `t`, and put
`Λ_t = ρ² N_t π_t`. If the key keeps `ρ`, each certificate bounds the mean variance. -/
def ClaimLooks : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N T : ℕ) (X : Sharing E N T) (ρ : ℝ) (π : ℕ → ℝ)
    (u : ℕ → Vec N T) (S : Sets N T) (i : Fin N), 0 < ρ → (∀ t ∈ levels N T, 0 < π t ∧ X.blur t ≤ 1 / π t) → X.Keeps ρ →
    i ∈ S.1 → Certificate N T u → ρ ^ 2 * bound N T (gain u S i) (fun t => ρ ^ 2 * sets N T t * π t) ≤ X.mean

/-- **The certificate along `P_j a`** has `A² = 𝓕`, and `𝓕` is the same at all pairs. -/
def ClaimBest : Prop :=
  ∀ (N T : ℕ) (S S' : Sets N T) (i i' : Fin N), i ∈ S.1 → i' ∈ S'.1 →
    let u := fun j => ‖(space N T j).starProjection (even S i)‖⁻¹ • (space N T j).starProjection (even S i)
    Certificate N T u ∧ (∑ t ∈ levels N T, gain u S i t) ^ 2 = factor S i ∧ factor S i = factor S' i'

/-- **Exact sums.** If each miss lies in every view, the mean variance is at least `𝓕` times the square of the mean deviation
of the key given a view. The noise plays no part. -/
def ClaimExact : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N T : ℕ) (X : Sharing E N T) (S : Sets N T) (i : Fin N),
    i ∈ S.1 → (∀ S' U, X.miss S' ∈ X.view U) → factor S i * (𝔼 U, Metric.infDist X.key (X.view U)) ^ 2 ≤ X.mean

/-- **The number `𝓕`** at 13 of 19 and 17 of 25. -/
def ClaimFactor : Prop :=
  (∀ (S : Sets 19 13), ∀ i ∈ S.1, factor S i ∈ Set.Icc 2.0465 2.0466) ∧ ∀ (S : Sets 25 17), ∀ i ∈ S.1, factor S i ∈ Set.Icc 2.2103 2.2104

/-! ## Keys on groups of `h` -/

/-- The windows of a set `Z` of `z` parties: `Z` itself if `z ≤ h`, and else the runs of `h` neighbours on the circle of its members
that start at the multiples of `gcd(z, h)`. The place of a member counts the members below it. -/
def windows (h : ℕ) (Z : Finset (Fin N)) : Finset (Finset (Fin N)) :=
  if #Z ≤ h then {Z} else
    (range (#Z / (#Z).gcd h)).image fun a => {p ∈ Z | (#{q ∈ Z | q < p} + #Z - a * (#Z).gcd h) % #Z < h}

/-- The number `ω_z` of windows. -/
def ω (h z : ℕ) : ℕ := if z ≤ h then 1 else z / z.gcd h

/-- The number `κ_z` of windows that hold one member. -/
def κ (h z : ℕ) : ℕ := if z ≤ h then 1 else h / z.gcd h

/-- The places `(z, j)` with a weight, where `j` counts the signers in the set: `j ≥ 2` only for `z ≤ min(h, 3)`. -/
def places (h z : ℕ) : Finset ℕ := if z ≤ min h 3 then Icc 1 z else {1}

/-- The number `n_{z,j}` of copies at a place in one rest of `T` signers. -/
def many (N T h z j : ℕ) : ℕ := κ h z * (T - 1).choose (j - 1) * (N - T).choose (z - j)

/-- The number of copies at a place in the rest of an honest signer on level `t` whose set holds honest parties alone. The
vector `c_{z,j}` has `t` times this number as its entry at `t`. -/
def inner (N T h z j t : ℕ) : ℕ := κ h z * (t - 1).choose (j - 1) * (N - T + 1 - t).choose (z - j)

/-- The matrix `G_z = ∑_j c_{z,j} c_{z,j}ᵀ / (n_{z,j} C(m, z) ω_z)`. -/
def gram (N T h z t t' : ℕ) : ℝ :=
  ∑ j ∈ places h z, (t * inner N T h z j t) * (t' * inner N T h z j t') / (many N T h z j * (N - T + 1).choose z * ω h z)

/-- The numbers of a key: copies exist for sets of 1 to `top` parties, with variances `α_z ρ²` and weights `γ_{z,j}`. -/
structure Numbers where
  top : ℕ
  α : ℕ → ℝ
  γ : ℕ → ℕ → ℝ

namespace Numbers
variable (K : Numbers)

/-- The names `(Z, H)` of the copies: a set and one of its windows. -/
def copies (N h : ℕ) : Finset (Finset (Fin N) × Finset (Fin N)) := {c | #c.1 ∈ Icc 1 K.top ∧ c.2 ∈ windows h c.1}

/-- The copies are independent, with the variances `α_z ρ²`. -/
def Drawn (h : ℕ) (ρ : ℝ) (n : Finset (Fin N) × Finset (Fin N) → E) : Prop :=
  ∀ c ∈ K.copies N h, ∀ c' ∈ K.copies N h, ⟪n c, n c'⟫_ℝ = if c = c' then K.α #c.1 * ρ ^ 2 else 0

/-- The copies that the rest of `i` in `S` reads. -/
def read (h : ℕ) (S : Sets N T) (i : Fin N) : Finset (Finset (Fin N) × Finset (Fin N)) :=
  {c ∈ K.copies N h | i ∈ c.2 ∧ #(c.1 ∩ S.1) ∈ places h #c.1}

/-- The rest of `i` in `S`, before its rounding. -/
def rest (h : ℕ) (n : Finset (Fin N) × Finset (Fin N) → E) (S : Sets N T) (i : Fin N) : E :=
  ∑ c ∈ K.read h S i, K.γ #c.1 #(c.1 ∩ S.1) • n c

/-- The number `e_t = 1 - t p(t)`, where `p(t)` sums the weights of an honest rest on copies of honest sets. -/
def gap (N T h t : ℕ) : ℝ := 1 - t * ∑ z ∈ Icc 1 K.top, ∑ j ∈ places h z, K.γ z j * inner N T h z j t

/-- Sizes stop at `m`, variances are positive, and copies and looks share one budget. -/
def Budget (N T h : ℕ) (Λ : ℕ → ℝ) : Prop :=
  K.top ≤ N - T + 1 ∧ (∀ z ∈ Icc 1 K.top, 0 < K.α z) ∧
    ∑ z ∈ Icc 1 K.top, (N - T + 1).choose z * ω h z / K.α z + ∑ t ∈ levels N T, Λ t * K.gap N T h t ^ 2 ≤ 1

end Numbers

/-- **The bound on groups.** Under the budget, each vector `g` with `gᵀ G_z g ≤ 1` at all sizes bounds the variance of each rest. -/
def ClaimGroups : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N T h : ℕ) (K : Numbers) (ρ : ℝ) (Λ g : ℕ → ℝ)
    (n : Finset (Fin N) × Finset (Fin N) → E) (S : Sets N T) (i : Fin N), 1 ≤ h → (∀ t ∈ levels N T, 0 < Λ t) →
    K.Drawn h ρ n → K.Budget N T h Λ → i ∈ S.1 →
    (∀ z ∈ Icc 1 K.top, ∑ t ∈ levels N T, ∑ t' ∈ levels N T, g t * gram N T h z t t' * g t' ≤ 1) →
    ρ ^ 2 * bound N T g Λ ≤ ‖K.rest h n S i‖ ^ 2

/-- **The numbers count what they name**: windows, sets on a level, copies at a place, the weights `p(t)` of an honest rest on
the copies whose set misses the coalition, and the precisions of these copies. -/
def ClaimCounts : Prop :=
  ∀ (N T h : ℕ) (K : Numbers) (U : Sets N (T - 1)) (S : Sets N T) (i : Fin N), 1 ≤ h → i ∈ S.1 →
    (∀ Z : Finset (Fin N), #(windows h Z) = ω h #Z ∧ (∀ H ∈ windows h Z, H ⊆ Z ∧ #H = min #Z h) ∧
      ∀ p ∈ Z, #{H ∈ windows h Z | p ∈ H} = κ h #Z) ∧
    (#(S.1 \ U.1) ∈ levels N T ∧ ∀ t ∈ levels N T, #{S' : Sets N T | #(S'.1 \ U.1) = t} = sets N T t) ∧
    (∀ z ∈ Icc 1 K.top, ∀ j ∈ places h z, #{c ∈ K.read h S i | #c.1 = z ∧ #(c.1 ∩ S.1) = j} = many N T h z j) ∧
    (i ∉ U.1 → 1 - #(S.1 \ U.1) * ∑ c ∈ K.read h S i with Disjoint c.1 U.1, K.γ #c.1 #(c.1 ∩ S.1) = K.gap N T h #(S.1 \ U.1)) ∧
    ∑ c ∈ K.copies N h with Disjoint c.1 U.1, 1 / K.α #c.1 = ∑ z ∈ Icc 1 K.top, (N - T + 1).choose z * ω h z / K.α z

/-- **The budget of a count for each set** gives the shared budget at `Λ_t = N_t / (t r)`. Here the copies have the variances
`α_z ρ²`, each less `δ`, a set may spend the charge `c`, and `r = 1 / (ρ² c)`. -/
def ClaimBudget : Prop :=
  ∀ (N T h : ℕ) (K : Numbers) (ρ δ c : ℝ), 0 < ρ → 0 ≤ δ → 0 < c → K.top ≤ N - T + 1 → (∀ z ∈ Icc 1 K.top, δ < K.α z * ρ ^ 2) →
    ∑ z ∈ Icc 1 K.top, (N - T + 1).choose z * ω h z / (K.α z * ρ ^ 2 - δ) +
      c * ∑ t ∈ levels N T, sets N T t * (K.gap N T h t ^ 2 / t) ≤ 1 / ρ ^ 2 →
    K.Budget N T h fun t => sets N T t / (t * (1 / (ρ ^ 2 * c)))

/-! ## The figures -/

/-- The counts `r` of the columns. If each set gives `n` releases on nonces of variance `σ²` and challenges of weight `τ`, then
`r = σ² / (n τ ρ²)`, so a small `r` means many releases. The column for no count is stated at `10⁻⁶`, which covers all smaller
`r` and exact looks. It asks for far more precise looks than `ClaimLone`, so it does not bind a key under a cap of `2^44`
attempts. There `ClaimLone` gives 2.210 for all sharings at 17 of 25. -/
def columns : List ℚ := [0.000001, 1.4, 23, 360, 1440]

/-- `T`, `N` and the lower values for all sharings. -/
def allRows : List (ℕ × ℕ × List ℚ) :=
  [(13, 19, [2.046, 1.866, 1.189, 0.547, 0.255]), (17, 25, [2.210, 2.066, 1.511, 0.955, 0.710])]

/-- `T`, `N`, `h` and the lower values for keys on groups of `h`, under the budget and at the listed places. -/
def groupRows : List (ℕ × ℕ × ℕ × List ℚ) :=
  [(13, 19, 2, [3.866, 3.190, 1.611, 0.598, 0.307]), (13, 19, 3, [2.937, 2.480, 1.305, 0.598, 0.307]),
   (13, 19, 7, [2.238, 2.038, 1.288, 0.598, 0.307]), (17, 25, 2, [4.864, 4.189, 2.526, 1.302, 0.822]),
   (17, 25, 3, [3.595, 3.141, 1.960, 1.034, 0.761]), (17, 25, 9, [2.397, 2.241, 1.635, 1.032, 0.761])]

/-- **The table.** Let each set have the count `r`. For all sharings, let looks on level `t` have a mean variance of at most `t r ρ²`.
For keys on groups, let the budget hold at `Λ_t = N_t / (t r)`. Then the variance over `ρ²` is at least the value `f` in the table. -/
def ClaimTable : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : ℝ), 0 < ρ →
    (∀ T N fs, (T, N, fs) ∈ allRows → ∀ r f, (r, f) ∈ columns.zip fs → ∀ X : Sharing E N T,
      (∀ t ∈ levels N T, X.blur t ≤ t * r * ρ ^ 2) → X.Keeps ρ → f * ρ ^ 2 ≤ X.mean) ∧
    ∀ T N h fs, (T, N, h, fs) ∈ groupRows → ∀ r f, (r, f) ∈ columns.zip fs →
      ∀ (K : Numbers) (n : Finset (Fin N) × Finset (Fin N) → E) (S : Sets N T), ∀ i ∈ S.1,
        K.Drawn h ρ n → K.Budget N T h (fun t => sets N T t / (t * r)) → f * ρ ^ 2 ≤ ‖K.rest h n S i‖ ^ 2

/-- **Many looks on each level.** At 17 of 25, with `Λ_t ≥ 1 / (1.01 m r t²)` at `r = 6.1 · 10⁻⁷`, the mean variance over `ρ²` lies
above `𝓕 - 10⁻⁵`. This `r` is not the count of the columns: it is `σ² D / (m Q τ ρ²)` for `D` attempts a release and `Q` attempts of
each party. Its value is computed outside Lean, on an estimated row at `Q = 2^44`. -/
def ClaimLone : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : Sharing E 25 17) (ρ : ℝ) (S : Sets 25 17), ∀ i ∈ S.1, 0 < ρ →
    (∀ t ∈ levels 25 17, X.blur t ≤ ρ ^ 2 * sets 25 17 t * (1.01 * 9 * 0.00000061 * t ^ 2)) → X.Keeps ρ →
    (factor S i - 0.00001) * ρ ^ 2 < X.mean

end LowerBounds.Looks
