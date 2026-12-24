import LowerBounds.Reject.Masked.Rows.Statement
/-! # A test that reads one rest pays the whole root of the factor

The model is that of `LowerBounds.Reject.Masked`: a set of `T` signers, hidden Gaussian vectors `E`, a key `E a`, equal Gaussian pieces,
a pass that shows the sum of the responses, and a statistical key-free proof in honest play, with error `ε` for each pass.
Here each signer `h` has a *rest*, a fixed vector `v_h` whose product with `ψ_h` is 1 and with the other `ψ_i` is 0, where `ψ_h` is
the direction that the coalition of all signers but `h` lacks. The test reads the data, coins and all of `E`. It reads each
piece only along its signer's rest: by *one score*, the product with `c E v_h` in widths of the nonce, or by a *latent*, the
products with all ring multiples of `E v_h`. Let `F` be the mean of `‖v_h‖²`, and `b = T b₀ √F` the length of the joint shift.

* `WholeRoot`: let `w < 1` with `τ w / n ≤ 1/2` bound each polynomial's share of `b₀²`. Take a cut `K ≥ 1` and a number `θ > 1` at which
  the share `x` of the passes that the error can explain is under 1. An attempt then passes with chance at most
  `(U / (1 - x) + ζ) / (1 - x)`. Here `U` is the mean of about `exp(-K c - c²/2)` over a length `c` whose square is gamma with mean
  `b²`. The logarithm of `U` is near `-K b - b²/2` while `(K + b) b` is small beside `n / (τ w)`, and `U` falls only as a power of `F` for long rests. The
  term `ζ` falls as `θ` grows, and `x` grows with `K`, `θ`, `ε` and `F`. Only the `T` coalitions inside the set are used. So for short
  rests `√F` enters the exponent, where the bound for any test has a chain value. At 17 signers and error `2^-64` the counts give back about a tenth of the
  added exponent (section 1 of `proofs/lower-bounds/whole-root.md`).
* `NearShare`: if the proof also covers a coalition with outsiders, the rests of the signers that it misses have products
  with its direction that sum nearly to 1, unless passes are rare or rests are long.
* `SomeLong`: at 17 of 25, rests that their signers hold and whose sums reach `1 - 2^-17` have `F ≥ 2.21` at some set. The least
  factor is 2.2103 (computed in `code/calc/variants/call_price_vectors.py`). This step is sharper than that in the proof of Corollary 3 of `proofs/lower-bounds/whole-root.md`, which has 2.20.
* `Sixty`: let *every* set of 17 among 25 sign in the class, under one key, with held rests of `F ≤ 2^40`, an opened commitment,
  the reference widths, a hard pair and a proof of error `2^-64` against all coalitions of 16. Then *some* set takes at least
  60 attempts for a pass. The bound for any test gives 27 (`LowerBounds.Reject.Masked.Counts`). A key may favour a set, and a key
  that serves listed sets alone gets only `WholeRoot` at each set's own `F`, about 17 attempts at `F = 1` (computed outside
  Lean).
* `PickSixty`: with a pick among `I` challenges on latents, some set passes with chance at most `I / 60`. This says nothing
  from `I = 60` on. The claim has the limits of `LowerBounds.Reject.Masked.Rows`: `I` counts each challenge that the test can name, the
  pick is shown, and no example shows that a pick gains.

**What lies outside.** The limits of `LowerBounds.Reject.Masked` and of its counts hold here too, but for the single challenge in
`PickSixty`. A test of the class cannot bound
what it shows: if it passes only sums under a bound, it never passes. So a test that holds the verifier's check on the
response, or reads the length of a piece, is outside. The claims bind a design that shows the response before this
check, with a proof that also covers the responses that the check refuses. Also outside are tests that read a piece along
several vectors, with other weights on the polynomials, or against another signer's key material, pieces that read the
key, rests that read the data, and keys that are screened at generation. Latents need an even degree `n` and a challenge in the ring. The counts for
keys drawn from seeds of small groups, for given keys and for wider nonces are not stated. The bounds limit proofs and
break no scheme. -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (Vec Hard)
open LowerBounds.Reject.Masked
open LowerBounds.Reject.Masked.Counts (Sets miss Sharing Signs)
open LowerBounds.Reject.Masked.Rows (Picks)

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D]

/-- How the test reads a piece. -/
inductive Kind
  | score
  | latent

/-- Multiplication by `X^j` modulo `X^n + 1`, for `j < n`. -/
def rot (j : Fin n) : Matrix (Fin n) (Fin n) ℝ := fun a b =>
  if a.val = b.val + j.val then 1 else if a.val + n = b.val + j.val then -1 else 0

/-- A matrix acts on each polynomial. -/
def act (C : Matrix (Fin n) (Fin n) ℝ) (x : Vec R n) : Vec R n := fun rk => ∑ k, C rk.2 k * x (rk.1, k)

/-- The product of two vectors in widths of the nonce. -/
def pair (S : Model T R n M D) (y x : Vec R n) : ℝ := ∑ rk, y rk * x rk / S.width rk.1 ^ 2

/-- The test reads the piece of `h` only along `v h`: two tuples of pieces with the same products pass alike. For a latent
the degree is even and the challenge is an element of the ring, so its score is a function of the latent. -/
def Reads (S : Model T R n M D) (v : Fin T → Fin M → ℝ) : Kind → Prop
  | .score => ∀ d E y y', (∀ h, pair S (y h) (act (S.chal d) (comb E (v h))) = pair S (y' h) (act (S.chal d) (comb E (v h)))) →
      S.acc d E y = S.acc d E y'
  | .latent => Even n ∧ (∀ d, ∃ c : Fin n → ℝ, S.chal d = ∑ j, c j • rot j) ∧ ∀ d E y y',
      (∀ h j, pair S (y h) (act (rot j) (comb E (v h))) = pair S (y' h) (act (rot j) (comb E (v h)))) →
      S.acc d E y = S.acc d E y'

/-- The class of tests. The coalition that misses `h` alone lacks `ψ h`, the `v h` are rests, the test reads along them, and the
proof is key-free with error `ε` against these `T` coalitions. The number `w` bounds the share of each polynomial in `b₀²`. -/
def InClass (S : Model T R n M D) (ψ v : Fin T → Fin M → ℝ) (k : Kind) (τ ε w : ℝ) : Prop :=
  S.Ok τ ∧ 0 < T ∧ 0 < S.base τ ∧
    (∀ h, S.key ⬝ᵥ ψ h = 1 ∧ ψ h ⬝ᵥ ψ h ≤ 1 ∧ ∀ i, v h ⬝ᵥ ψ i = if i = h then 1 else 0) ∧ Reads S v k ∧
    0 < ε ∧ Masked.KeyFree S (fun h => {h}) ψ ε ∧ (∀ r, S.weight τ r ≤ w) ∧ τ * w / n ≤ 1 / 2 ∧ w < 1

/-- The mean `F` of the squared lengths of the rests. -/
def factor (v : Fin T → Fin M → ℝ) : ℝ := (∑ h, v h ⬝ᵥ v h) / T

/-- The share `ω²(A)` of the signers in `A` in the squared lengths. -/
def share (v : Fin T → Fin M → ℝ) (A : Finset (Fin T)) : ℝ := (∑ h ∈ A, v h ⬝ᵥ v h) / (T * factor v)

/-- The number `B_N²`, which measures how far the weight on the tail beyond `K` magnifies an error in single pieces: the sum over
`k` of `1/k` times the mean of `both K (ω²(A)) - 1` over the sets `A` of `k` signers. -/
def weightSq (K : ℝ) (v : Fin T → Fin M → ℝ) : ℝ :=
  ∑ k ∈ Icc 1 T, 1 / (k : ℝ) * ((∑ A ∈ powersetCard k univ, (both K (share v A) - 1)) / T.choose k)

/-- The mean of `exp(-b Y)` for a standard normal `Y` above `K`. -/
def above (K b : ℝ) : ℝ := exp (b ^ 2 / 2) * tail (K + b) / tail K

/-- The function `u(χ)`: what a joint shift of length `χ` leaves of the passes at depth `K`, about `exp(-K χ - χ²/2)`. -/
def keep (K χ : ℝ) : ℝ := above K (χ / 2) ^ 2 * exp (-χ ^ 2 / 2)

/-- The number `U`: the mean of `u(χ)`, where `χ²` is gamma with mean `m` and shape `1 / (2 ς)`. -/
def kept (K m ς : ℝ) : ℝ := ∫ t, keep K √t ∂gammaMeasure (1 / (2 * ς)) (1 / (2 * ς * m))

/-- The number `G = g T (1 + θ (F - 1))`, the factor from the error against a coalition to the variance of the test in single
pieces. Here `ς = τ w / n` bounds the share of one direction in a shift, and `θ` is the excess over their means that the fixed parts
of the shifts may have. -/
def gap (k : Kind) (T F w ς θ : ℝ) : ℝ :=
  (match k with | .score => (1 + ς) / (1 - ς) ^ 2 | .latent => 1 / (1 - w) ^ 2) * T * (1 + θ * (F - 1))

/-- The chance `ζ` of the rare values of `E` with a larger excess, which the proof sets aside. -/
def rare (k : Kind) (T n w ς θ : ℝ) : ℝ :=
  match k with
  | .score => T * exp (-(θ - 1 - log θ) / (2 * ς))
  | .latent => T * n / 2 * exp (-(θ - 1 - log θ) / w)

/-- **The whole root enters.** For `K ≥ 1`, `θ > 1` and `x < 1`, the chance `p` of a pass has `(1 - x) p ≤ U / (1 - x) + ζ`. -/
def WholeRoot : Prop :=
  ∀ (T R n M : ℕ) (D : Type) [MeasurableSpace D] (S : Model T R n M D) (ψ v : Fin T → Fin M → ℝ) (k : Kind) (τ ε w K θ : ℝ),
    InClass S ψ v k τ ε w → 1 ≤ K → 1 < θ →
    let ς := τ * w / n
    let x := (1 + √(weightSq K v)) * √(gap k T (factor v) w ς θ * ε)
    x < 1 → S.pass ≤ ENNReal.ofReal ((kept K (T ^ 2 * factor v * S.base τ) ς / (1 - x) + rare k T n w ς θ) / (1 - x))

/-- **The rests share the key.** Let the proof also cover a coalition that misses the signers in `A` and lacks `φ`, and let the
chance `p` of a pass be positive. Then `δ = 1 - ∑_{h ∈ A} ⟨v_h, φ⟩` is small. -/
def NearShare : Prop :=
  ∀ (T R n M : ℕ) (D : Type) [MeasurableSpace D] (S : Model T R n M D) (ψ v : Fin T → Fin M → ℝ) (k : Kind) (τ ε w θ : ℝ)
    (A : Finset (Fin T)) (φ : Fin M → ℝ), InClass S ψ v k τ ε w → 1 < θ →
    A.Nonempty → S.key ⬝ᵥ φ = 1 → φ ⬝ᵥ φ ≤ 1 → Masked.KeyFree S (fun _ : Unit => A) (fun _ => φ) ε →
    let ς := τ * w / n
    let p := S.pass.toReal
    let V := √(1 / S.base τ + 2 * (1 + T ^ 2 * factor v))
    0 < p → |1 - ∑ h ∈ A, v h ⬝ᵥ φ| * (1 - 2 * √(ε / p)) ≤
      V * (2 * √(ε / p) + 2 * √(gap k T (factor v) w ς θ * ε / p) + √(rare k T n w ς θ) / p)

/-- The signers of `S` have rests and hold them: `v h` is orthogonal to `ψ J` for each coalition `J` that holds `h`, and has the product
1 with the direction of the coalition that misses `h` alone. -/
def Held {N : ℕ} (ψ : Sets N (T - 1) → Fin M → ℝ) (S : Sets N T) (v : Fin T → Fin M → ℝ) : Prop :=
  ∀ J h, (h ∉ miss S J → v h ⬝ᵥ ψ J = 0) ∧ (miss S J = {h} → v h ⬝ᵥ ψ J = 1)

/-- **Some set has long rests.** At 17 of 25, let all directions have length at most 1, let each set have held rests, and let
the products of each coalition's direction with the rests that it misses sum to `1 - 2^-17` or more. Then some `F` is 2.21 or
more. -/
def SomeLong : Prop :=
  ∀ (M : ℕ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (v : Sets 25 17 → Fin 17 → Fin M → ℝ), (∀ J, ψ J ⬝ᵥ ψ J ≤ 1) →
    (∀ S, Held ψ S (v S)) → (∀ S J, 1 - 1 / 2 ^ 17 ≤ ∑ h ∈ miss S J, v S h ⬝ᵥ ψ J) → ∃ S, 2.21 ≤ factor (v S)

/-- **The count at 17 of 25.** Let every set of 17 sign as in `LowerBounds.Reject.Masked.Counts.AnySharing`, with held rests of
`F ≤ 2^40` and a test that reads along them, of either kind. Then some set passes with chance at most 1/60. -/
def Sixty : Prop :=
  ∀ (M : ℕ) (D : Type) [MeasurableSpace D] (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (ρ₁ ρ₂ : ℝ)
    (P : Sets 25 17 → Model 17 11 256 M D) (v : Sets 25 17 → Fin 17 → Fin M → ℝ) (k : Sets 25 17 → Kind),
    Sharing a ψ → 0 < ρ₁ → 0 < ρ₂ → Hard ρ₂ ρ₁ →
    (∀ S, Signs a ψ ρ₁ ρ₂ S (P S) ∧ Held ψ S (v S) ∧ factor (v S) ≤ 2 ^ 40 ∧ Reads (P S) (v S) (k S)) →
    ∃ S, (P S).pass ≤ 1 / 60

/-- **Many challenges.** Let each set pick among `I` challenges as in `LowerBounds.Reject.Masked.Rows.PickCounts`, where the chance of each
pick reads latents along held rests of `F ≤ 2^40`. Then some set passes with chance at most `I / 60`. -/
def PickSixty : Prop :=
  ∀ (M I : ℕ) (D : Type) [MeasurableSpace D] (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (ρ₁ ρ₂ : ℝ)
    (P : Sets 25 17 → Fin I → Model 17 11 256 M D) (v : Sets 25 17 → Fin 17 → Fin M → ℝ),
    Sharing a ψ → 0 < ρ₁ → 0 < ρ₂ → Hard ρ₂ ρ₁ →
    (∀ S, Picks a ψ ρ₁ ρ₂ S (P S) ∧ Held ψ S (v S) ∧ factor (v S) ≤ 2 ^ 40 ∧ ∀ i, Reads (P S i) (v S) .latent) →
    ∃ S, ∑ i, (P S i).pass ≤ I / 60

end LowerBounds.Reject.Rests
