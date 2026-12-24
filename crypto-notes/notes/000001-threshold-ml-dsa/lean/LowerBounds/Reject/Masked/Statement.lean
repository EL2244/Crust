import LowerBounds.Reject.Gauss.Statement
/-! # A joint test under masks still pays for the sharing

A set of `T` signers signs with a short sharing of the key. Hidden vectors `E = (e_1, …, e_M)` are Gaussian, and the key is
the combination `E a`. The signers draw equal Gaussian pieces of the nonce. Any test reads all pieces and `E`, and a pass
shows only the sum `z = ∑ y_h + c E a`. A coalition `J` is known by the set of signers that it misses and by a vector `ψ_J`,
the direction of the hidden vectors that it lacks. The proof is key-free in honest play: for each coalition it produces
the sum on a pass from the data, the pieces that the coalition holds and all of `E` but its component along `ψ_J`. It is
statistical, and its error is a squared Hellinger distance with no factor 1/2, counted for each pass
(`LowerBounds.Reject.Gauss.ErrorOrders` compares it with other measures).

A *chain* merges the signers step by step into blocks. A coalition that misses signers of one block only sees all sums
over blocks. The chain gives each signer's piece a shift `Ξ_h`, the shortest that fits the coalitions of each level, and
the *chain value* `∑ ‖Ξ_h‖² / T` takes the place of the sharing's factor in the exponent.

* `LowerBound`: an attempt passes with chance at most about `exp(-K b)`, where `b = T b₀ √(chain value)` is the length of
  the joint shift, in closed form for any chain and parameters. `LowerBounds.Reject.Masked.Sharp` has it with smaller losses.
* `FirstLevel`: the same from the `T` coalitions that miss one signer each, with smaller losses.
* `ShiftExists` and `UnderFactor`: each chain has its shifts, and its value is at most the factor of any sharing with
  these `ψ_J`.

No part, share or score is assumed. Only the products of the `ψ_J` enter. The data may have any distribution. They are
independent of `E` and of the pieces, so they hold neither the commitment nor the public key.

**What lies outside.** Pieces are equal real Gaussians that do not read the key. One real sharing acts on all
coefficients, and one list of deviations serves all coalitions. The model has no verifier. The chain starts from the
coalitions that miss one signer each, so designs that allow fewer than `T - 1` corrupt parties are outside. The claims
bound one attempt on fresh states. Shares that are uniform modulo `q`, simulations that read the commitment or the
public key, computational proofs, many challenges for one nonce and runs that keep a memory are not covered. The bound
limits proofs and breaks no scheme. The folders below treat counts (`Counts`, `Rows`) and many challenges (`Rows`). -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (Vec hell discount)
open scoped ENNReal NNReal InnerProductSpace

/-- One signer set of `T` signers, with `M` hidden vectors of `R` polynomials of `n` coefficients. -/
structure Model (T R n M : ℕ) (D : Type) [MeasurableSpace D] where
  /-- The distribution of the public data. -/
  data : Measure D
  /-- The challenge under the data `d`, as a matrix that acts on each polynomial. -/
  chal : D → Matrix (Fin n) (Fin n) ℝ
  /-- The nonce's width (standard deviation) on polynomial `r`. -/
  width : Fin R → ℝ
  /-- The deviation of each hidden vector on polynomial `r`. -/
  spread : Fin R → ℝ
  /-- The key is the combination of the hidden vectors with these coefficients. -/
  key : Fin M → ℝ
  /-- The chance that the test passes, given the data, the hidden vectors and all pieces. Coins are averaged into it. -/
  acc : D → (Fin M → Vec R n) → (Fin T → Vec R n) → ℝ≥0

variable {T R n M L : ℕ} {D ι : Type} [MeasurableSpace D]

/-- The combination `E x = ∑ x_k e_k` of the hidden vectors. -/
def comb (E : Fin M → Vec R n) (x : Fin M → ℝ) : Vec R n := ∑ k, x k • E k

/-- All of `E` but its component along `ψ`. -/
def off (ψ : Fin M → ℝ) (E : Fin M → Vec R n) : Fin M → Vec R n := fun k => E k - (ψ k / (ψ ⬝ᵥ ψ)) • comb E ψ

namespace Model
variable (S : Model T R n M D)

/-- The hidden vectors: independent centred Gaussian coefficients, of deviation `spread r` on polynomial `r`. -/
def hidden : Measure (Fin M → Vec R n) :=
  Measure.pi fun _ => Measure.pi fun rk => gaussianReal 0 (S.spread rk.1 ^ 2).toNNReal

/-- The pieces: independent, Gaussian and equal, of variance `width² / T`. -/
def pieces : Measure (Fin T → Vec R n) :=
  Measure.pi fun _ => Measure.pi fun rk => gaussianReal 0 (S.width rk.1 ^ 2 / T).toNNReal

/-- What a pass shows: the sum of the pieces plus the challenge times the key. -/
def shown (d : D) (E : Fin M → Vec R n) (y : Fin T → Vec R n) : Vec R n :=
  ∑ h, y h + fun rk => ∑ k, S.chal d rk.2 k * comb E S.key (rk.1, k)

/-- The data have a probability distribution, challenge and test are measurable, the test is a chance and widths are
positive. The challenge's squared entries sum to `n τ`, and it stretches no vector by more than `τ`. -/
def Ok (τ : ℝ) : Prop :=
  IsProbabilityMeasure S.data ∧ (∀ a b, Measurable fun d => S.chal d a b) ∧
    Measurable (fun p : D × (Fin M → Vec R n) × (Fin T → Vec R n) => S.acc p.1 p.2.1 p.2.2) ∧ (∀ d E y, S.acc d E y ≤ 1) ∧
    (∀ r, 0 < S.width r) ∧ 0 < τ ∧ ∀ d, ∑ a, ∑ b, S.chal d a b ^ 2 = n * τ ∧
      ∀ v : Fin n → ℝ, ∑ b, (∑ a, S.chal d a b * v a) ^ 2 ≤ τ ^ 2 * ∑ a, v a ^ 2

/-- The chance that an attempt passes. -/
def pass : ℝ≥0∞ := ∫⁻ d, ∫⁻ E, ∫⁻ y, S.acc d E y ∂S.pieces ∂S.hidden ∂S.data

/-- The distribution of the shown sum on a pass, given the data, `E` and the pieces `x h` of the signers outside `A`. The
pieces of the signers in `A` are drawn. Its mass is the chance of a pass. -/
def passDist (A : Finset (Fin T)) (d : D) (E : Fin M → Vec R n) (x : Fin T → Vec R n) : Measure (Vec R n) :=
  (S.pieces.withDensity fun y => S.acc d E (A.piecewise y x)).map fun y => S.shown d E (A.piecewise y x)

/-- The error of a simulation `G` against a coalition that misses the signers in `A` and lacks the direction `ψ`: the mean,
over the data, the pieces `x` and `E`, of the squared Hellinger distance between the density of `passDist` and `G`. The
simulation reads the data, `x` and `E` off `ψ`. The entries of `x` in `A` are separate draws, so they give it coins and
nothing more. Both densities times the density of the coalition's pieces are those of the coalition's whole view. -/
def simError (A : Finset (Fin T)) (ψ : Fin M → ℝ)
    (G : D × (Fin M → Vec R n) × (Fin T → Vec R n) × Vec R n → ℝ) : ℝ≥0∞ :=
  ∫⁻ d, ∫⁻ x, ∫⁻ E, ∫⁻ z, ENNReal.ofReal (hell ((S.passDist A d E x).rnDeriv volume z).toReal (G (d, off ψ E, x, z)))
    ∂volume ∂S.hidden ∂S.pieces ∂S.data

/-- The squared length `b₀²` of the shift by one hidden vector, in widths of the nonce. -/
def base (τ : ℝ) : ℝ := ∑ r, n * τ * S.spread r ^ 2 / S.width r ^ 2

/-- The share `w_r` of polynomial `r` in that sum. -/
def weight (τ : ℝ) (r : Fin R) : ℝ := n * τ * S.spread r ^ 2 / S.width r ^ 2 / S.base τ

end Model

/-- A chain of levels `0, …, L` with its coalitions, which have the index `ι`. -/
structure Chain (T M L : ℕ) (ι : Type) where
  /-- The signers that coalition `J` misses. -/
  miss : ι → Finset (Fin T)
  /-- The direction `ψ_J` of the hidden vectors that `J` lacks. -/
  lack : ι → Fin M → ℝ
  /-- Two signers lie in one block of level `r` if they have the same value here. -/
  block : Fin (L + 1) → Fin T → ℕ
  /-- The first level that holds `J`. All later levels hold it too. -/
  level : ι → Fin (L + 1)
  /-- The coalition that misses signer `h` alone. -/
  first : Fin T → ι
  /-- The pad `μ_J`, the squared weight of a new hidden vector that nothing reads. -/
  pad : ι → ℝ

namespace Chain
variable [Fintype ι] [DecidableEq ι] (X : Chain T M L ι)

/-- Each coalition misses some signers, all in one block of its level, and has `⟨a, ψ⟩ = 1` and `‖ψ‖ ≤ 1`. Blocks start as
single signers and only merge. Level 0 holds the `T` coalitions that miss one signer each, and no other. The last level
need not be one block. -/
def Ok (a : Fin M → ℝ) : Prop :=
  (∀ J, (X.miss J).Nonempty ∧ (∀ i ∈ X.miss J, ∀ j ∈ X.miss J, X.block (X.level J) i = X.block (X.level J) j) ∧
    a ⬝ᵥ X.lack J = 1 ∧ X.lack J ⬝ᵥ X.lack J ≤ 1 ∧ 0 ≤ X.pad J) ∧ Function.Injective (X.block 0) ∧
    (∀ r r', r ≤ r' → ∀ i j, X.block r i = X.block r j → X.block r' i = X.block r' j) ∧
    (∀ h, X.miss (X.first h) = {h}) ∧ ∀ J, X.level J = 0 ↔ ∃ h, X.first h = J

/-- The projection on the vectors that are constant on the blocks of level `r`, and 0 after the last level. -/
def avg (r : ℕ) (i j : Fin T) : ℝ :=
  if h : r < L + 1 then
    if X.block ⟨r, h⟩ i = X.block ⟨r, h⟩ j then 1 / #{k | X.block ⟨r, h⟩ k = X.block ⟨r, h⟩ i} else 0
  else 0

/-- The padded vector `ψ_J + √μ_J δ_J`. -/
def padded (J : ι) : EuclideanSpace ℝ (Fin M ⊕ ι) :=
  WithLp.toLp 2 (Sum.elim (X.lack J) fun J' => if J' = J then √(X.pad J) else 0)

/-- The span of the padded vectors of the levels before `r`. -/
def span (r : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin M ⊕ ι)) := Submodule.span ℝ (X.padded '' {J | (X.level J : ℕ) < r})

/-- What level `r` adds to the span: the complement of the earlier levels in the span up to `r`. -/
def fresh (r : Fin (L + 1)) : Submodule ℝ (EuclideanSpace ℝ (Fin M ⊕ ι)) := X.span (r + 1) ⊓ (X.span r)ᗮ

/-- `Ξ h` is the chain's shift of signer `h`. Let `u` be the part of `h`'s unit vector that is constant on the blocks of level
`r` and has mean zero on those of level `r + 1`. Then `ξ r h` lies in the span up to level `r`, and its product with the padded
vector of each coalition `J` there is the value of `u` on the signers that `J` misses. -/
def Shift (Ξ : Fin T → EuclideanSpace ℝ (Fin M ⊕ ι)) : Prop :=
  ∃ ξ : Fin (L + 1) → Fin T → EuclideanSpace ℝ (Fin M ⊕ ι), (∀ h, Ξ h = ∑ r, ξ r h) ∧
    ∀ (r : Fin (L + 1)) h, ξ r h ∈ X.span (r + 1) ∧ ∀ J, X.level J ≤ r → ∀ i ∈ X.miss J, ⟪X.padded J, ξ r h⟫_ℝ = X.avg r i h - X.avg (r + 1) i h

/-- The share `ϑ_r` of level `r` in the squared length of the shifts. -/
def share (Ξ : Fin T → EuclideanSpace ℝ (Fin M ⊕ ι)) (r : Fin (L + 1)) : ℝ :=
  (∑ h, ‖(X.fresh r).starProjection (Ξ h)‖ ^ 2) / ∑ h, ‖Ξ h‖ ^ 2

/-- The Gram matrix of the padded vectors of level 0, scaled to unit diagonal, has no eigenvalue under `lam`. -/
def Gap (lam : ℝ) : Prop :=
  ∀ c : Fin T → ℝ, lam * ∑ h, c h ^ 2 * ‖X.padded (X.first h)‖ ^ 2 ≤ ‖∑ h, c h • X.padded (X.first h)‖ ^ 2

/-- The Gram matrix of the shifts' parts on level 0 has no eigenvalue over `ς` times its trace. -/
def Peak (Ξ : Fin T → EuclideanSpace ℝ (Fin M ⊕ ι)) (ς : ℝ) : Prop :=
  ∀ c : Fin T → ℝ, ‖∑ h, c h • (X.fresh 0).starProjection (Ξ h)‖ ^ 2 ≤
    ς * (∑ h, ‖(X.fresh 0).starProjection (Ξ h)‖ ^ 2) * ∑ h, c h ^ 2

/-- The sum of `Λ_r²` over the later levels of positive share, where `Λ_r = (∑_J (1 + 1/μ_J)^(q/2))^(1/q)` over the
coalitions up to level `r`. -/
def crowd (Ξ : Fin T → EuclideanSpace ℝ (Fin M ⊕ ι)) (q : ℝ) : ℝ :=
  ∑ r with r ≠ 0 ∧ X.share Ξ r ≠ 0, ((∑ J with X.level J ≤ r, (1 + 1 / X.pad J) ^ (q / 2)) ^ (1 / q)) ^ 2

end Chain

/-- The chain value `F_c`. -/
def value {V : Type} [NormedAddCommGroup V] (Ξ : Fin T → V) : ℝ := (∑ h, ‖Ξ h‖ ^ 2) / T

/-- A *key-free* proof in honest play, with error `ε` for each pass, against each coalition. -/
def KeyFree (S : Model T R n M D) (miss : ι → Finset (Fin T)) (lack : ι → Fin M → ℝ) (ε : ℝ) : Prop :=
  ∀ J, ∃ G, Measurable G ∧ S.simError (miss J) (lack J) G ≤ ENNReal.ofReal ε * S.pass

/-- The chance `1 / B²` that a standard normal `Y` exceeds `K`. The weight `W` is `B²` there, and 0 elsewhere. -/
def tail (K : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Ioi K)

/-- The number `L = (E W Y^(-κ))^(-1/κ)`, about `K + 1/K`. -/
def depth (K κ : ℝ) : ℝ := ((∫ y in Set.Ioi K, y ^ (-κ) ∂gaussianReal 0 1) / tail K) ^ (-1 / κ)

/-- The mean `E W(Y) W(Y')` for standard normals of correlation `ϱ`. -/
def both (K ϱ : ℝ) : ℝ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).real {p | K < p.1 ∧ K < ϱ * p.1 + √(1 - ϱ ^ 2) * p.2} / tail K ^ 2

/-- **The lower bound in closed form.** Here `b² = T² F_c b₀²`, the number `ℓ²` is at least `b² τ w_r / n` for all `r`, `late` is
the share of the levels after the first, and `(α, α')` and `(s, s')` are pairs of conjugate exponents. The term `x₁` is the
error of the coalitions of level 0, and `x₂` that of the later levels. -/
def LowerBound : Prop :=
  ∀ (T R n M L : ℕ) (D ι : Type) [MeasurableSpace D] [Fintype ι] [DecidableEq ι] (S : Model T R n M D) (X : Chain T M L ι)
    (Ξ : Fin T → EuclideanSpace ℝ (Fin M ⊕ ι)) (τ ε K κ lam ς α α' s s' ℓ : ℝ),
    S.Ok τ → X.Ok S.key → (∀ J, 0 < X.pad J) → X.Shift Ξ → 0 < ε → KeyFree S X.miss X.lack ε →
    0 < K → 0 < κ → 0 < lam → X.Gap lam → X.Peak Ξ ς → ς ≤ 1 → α.HolderConjugate α' → s.HolderConjugate s' →
    let b := T * √(value Ξ * S.base τ)
    let late := 1 - X.share Ξ 0
    let j := max 1 (κ * α / 2)
    let ϱ := (2 * s' - 1) * late
    let ω := 2 * ℓ ^ 2 - log (1 - 2 * α' * ℓ ^ 2) / (2 * α')
    let x₁ := √(1 / tail K) * √(2 * T * ε / lam)
    let x₂ := 2 * √(ε * exp κ) * (1 - (s ^ 2 - s) * ℓ ^ 2) ^ (-(b ^ 2 / (4 * s * ℓ ^ 2))) *
      √(both K ϱ * X.crowd Ξ (1 / (1 - 1 / (2 * s'))))
    (∀ r, b ^ 2 * τ * S.weight τ r / n ≤ ℓ ^ 2) → (∀ r, 2 * j * τ * S.weight τ r < n) → 2 * α' * ℓ ^ 2 < 1 →
    (s ^ 2 - s) * ℓ ^ 2 < 1 → ϱ < 1 →
    κ ≤ depth K κ * b * (discount n (j * τ * ς) (S.weight τ) ^ ((1 - late) / 2) * discount n (j * τ) (S.weight τ) ^ (late / 2)) →
    x₁ + x₂ < 1 → S.pass ≤ ENNReal.ofReal (exp (-κ + ω) / ((1 - x₁) * (1 - x₁ - x₂)))

/-- **The first level alone.** With one level, pads may be 0, and the losses `ω` and `x₂` vanish. -/
def FirstLevel : Prop :=
  ∀ (T R n M : ℕ) (D ι : Type) [MeasurableSpace D] [Fintype ι] [DecidableEq ι] (S : Model T R n M D) (X : Chain T M 0 ι)
    (Ξ : Fin T → EuclideanSpace ℝ (Fin M ⊕ ι)) (τ ε K κ lam ς : ℝ),
    S.Ok τ → X.Ok S.key → X.Shift Ξ → 0 < ε → KeyFree S X.miss X.lack ε →
    0 < K → 0 < κ → 0 < lam → X.Gap lam → X.Peak Ξ ς → ς ≤ 1 →
    let b := T * √(value Ξ * S.base τ)
    let j := max 1 (κ / 2)
    let x₁ := (1 + √(1 / tail K)) * √(T * ε / lam)
    (∀ r, 2 * j * τ * S.weight τ r < n) → κ ≤ depth K κ * b * √(discount n (j * τ * ς) (S.weight τ)) → x₁ < 1 →
    S.pass ≤ ENNReal.ofReal (exp (-κ) / (1 - x₁) ^ 2)

/-- **Each chain has its shifts**, if all pads are positive, or if it has a single level and the Gram matrix of that level is invertible. -/
def ShiftExists : Prop :=
  ∀ (T M L : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (X : Chain T M L ι) (a : Fin M → ℝ), X.Ok a →
    ((∀ J, 0 < X.pad J) ∨ L = 0 ∧ ∃ lam, 0 < lam ∧ X.Gap lam) → ∃! Ξ, X.Shift Ξ

/-- **The chain value lies under the factor.** Let parts `v h` sum to `a`, with `v h` orthogonal to `ψ_J` for each coalition
that does not miss `h`. Then the chain value is at most the mean squared length of the parts. -/
def UnderFactor : Prop :=
  ∀ (T M L : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (X : Chain T M L ι) (a : Fin M → ℝ) (v : Fin T → Fin M → ℝ)
    (Ξ : Fin T → EuclideanSpace ℝ (Fin M ⊕ ι)), X.Ok a → X.Shift Ξ → ∑ h, v h = a →
    (∀ J h, h ∉ X.miss J → v h ⬝ᵥ X.lack J = 0) → value Ξ ≤ (∑ h, v h ⬝ᵥ v h) / T

end LowerBounds.Reject.Masked
