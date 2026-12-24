import LowerBounds.Reject.Statement
/-! # Local nonces in the Gaussian model: what key-free proofs cost in attempts

`T` parties sign. Party `j` holds a key part `u` and a nonce piece `y`, both Gaussian with independent coefficients.
Once the challenge `c` is known it offers the response `z = y + c u`. A test of any kind then passes or rejects the
attempt, and a pass shows the responses. For each party `j` in turn, the other `T - 1` parties are corrupt.

The usual security proof is *key-free*: it produces an honest party's accepted response without reading its key part.
It may err a little, by `ε` for each accepted response. Corrupt parties have *free inputs*: after seeing the public
data, each may redraw its honest state until the state falls in a set of its choice.

* `LowerBound`: an attempt passes with chance at most about `exp(-K T^1.5 b₀)` while `b₀ √T` stays under about 1/4, and
  about `exp(-2 T)` beyond, in closed form for any parameters. Here `b₀` is the length of the shift `c u` of the
  narrowest key part allowed, in units of the nonce's widths.
* `OneConstant`: at `ε = 2^-64` and ML-DSA-65's ring and challenge weight, `K = 7.37` serves for `0.02 ≤ b₀ √T ≤ 0.26`, if
  `b₀` is taken at weights up to 0.11, so that the shift is spread over ten or more polynomials.
  `AnyWidths` draws `b₀` from a curve of hard key parts.
* `LocalTests`: if each party tests its own state alone, nearly the same bound holds when the proof covers honest play
  alone.
* `AttemptsMldsa65`: with an opened commitment, so that a pass shows the responses on `s₁` and on `s₂`, at chosen
  reference widths and for key parts that an estimate calls as hard to recover as a whole ML-DSA-65 key (`b₀` about
  0.02), a pass takes at least 66 attempts at `T = 9`, 1,500 at `T = 13` and 60,000 at `T = 17`. The counts fall fast
  for narrower key parts.
* `ErrorOrders`: the error is measured in squared Hellinger distance. Point by point it lies below the integrands of
  the `L¹` distance (twice the statistical distance), of relative entropy and of the Hellinger divergences of order 1/2 and more, taken
  between the densities on a pass as they stand, with no normalization. So a statistical distance of `ε / 2` counts as
  an error of `ε`.

The reason: at a fixed response, the logarithm of the density varies over key parts with a deviation `b`, the shift's
length in widths of the piece. An error of `2^-64` can ignore only key parts beyond about 8 deviations, so one party
keeps about `e^(-8 b)` of its responses. A piece is `√T` times narrower than the nonce, so `b` is about `b₀ √T`, and
free inputs make the `T` losses multiply.

What lies outside. The model has no verifier, so widths are premises. The data are independent of the states, so they
hold neither the commitment nor the public key, and a simulation whose responses depend on the public key is not
covered. Neither are computational proofs, key parts that depend on each other, or fewer than `T - 1` corrupt parties.
Values are real and Gaussian, and `LowerBounds.Reject.Discrete` treats integers. Nonces on balls or boxes, keys screened at
generation and challenges steered by the parties are other classes. If the commitment stays hidden, only the five
polynomials on `s₁` show and `b₀` is far smaller. If corrupt parties must fix their states before the challenge, only the weaker bound of
`LowerBounds.Reject.Checked` is proved, and the true price is open. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open MeasureTheory ProbabilityTheory Real Function Common
open scoped ENNReal NNReal

/-- A vector of `R` polynomials with `n` real coefficients each. -/
abbrev Vec (R n : ℕ) := Fin R × Fin n → ℝ

/-- A party's state: its key part and its nonce piece. -/
abbrev State (R n : ℕ) := Vec R n × Vec R n

/-- The Gaussian model. The data `d` are public and independent of the states: the challenge and any such values that
the test and the simulation read. Coins of the parties and of a dealer are averaged into `acc`. -/
structure Model (T R n : ℕ) (D : Type) where
  /-- The distribution of the public data. -/
  data : PMF D
  /-- The challenge under the data `d`, as a matrix that acts on each polynomial. -/
  chal : D → Matrix (Fin n) (Fin n) ℝ
  /-- The nonce's width (standard deviation) on polynomial `r`. -/
  width : Fin R → ℝ
  /-- Party `j`'s share of the nonce's variance on polynomial `r`. -/
  share : Fin T → Fin R → ℝ
  /-- The deviation of party `j`'s key part on polynomial `r`. -/
  spread : Fin T → Fin R → ℝ
  /-- The chance that the test passes, given the data and the states that the parties feed it. -/
  acc : D → (Fin T → State R n) → ℝ

/-- A corrupt party's strategy: after seeing the data `d`, it redraws honest states until one falls in `B d`. -/
abbrev Strategy (R n : ℕ) (D : Type) := D → Set (State R n)

variable {T R n : ℕ} {D : Type}

/-- An honest party keeps its first draw. -/
def honest : Strategy R n D := fun _ => Set.univ

/-- The squared Hellinger distance between two densities at a point, with no factor 1/2. -/
def hell (a b : ℝ) : ℝ := (√a - √b) ^ 2

namespace Model
variable (M : Model T R n D)

/-- The challenge times a key part, polynomial by polynomial. -/
def mul (d : D) (u : Vec R n) : Vec R n := fun rk => ∑ k, M.chal d rk.2 k * u (rk.1, k)

/-- Party `j`'s key part: independent centred Gaussian coefficients, of deviation `spread j r` on polynomial `r`. -/
def keyDist (j : Fin T) : Measure (Vec R n) :=
  Measure.pi fun rk => gaussianReal 0 (M.spread j rk.1 ^ 2).toNNReal

/-- The variance of party `j`'s nonce piece on polynomial `r`. -/
def pieceVar (j : Fin T) (r : Fin R) : ℝ≥0 := (M.share j r * M.width r ^ 2).toNNReal

/-- Party `j`'s nonce piece: independent centred Gaussian coefficients. -/
def pieceDist (j : Fin T) : Measure (Vec R n) := Measure.pi fun rk => gaussianReal 0 (M.pieceVar j rk.1)

/-- The density of party `j`'s nonce piece. -/
def pieceDensity (j : Fin T) (y : Vec R n) : ℝ := ∏ rk, gaussianPDFReal 0 (M.pieceVar j rk.1) (y rk)

/-- The honest distribution of party `j`'s state. It does not depend on the data, and key part and piece are
independent. -/
def stateDist (j : Fin T) : Measure (State R n) := (M.keyDist j).prod (M.pieceDist j)

/-- *Free inputs*: any measurable sets of positive chance are allowed. -/
def Allowed (j : Fin T) (B : Strategy R n D) : Prop := ∀ d, MeasurableSet (B d) ∧ M.stateDist j (B d) ≠ 0

/-- The distribution of all parties' states when party `i` plays `B i`. The parties draw independently. -/
def playDist (B : Fin T → Strategy R n D) (d : D) : Measure (Fin T → State R n) :=
  Measure.pi fun i => (M.stateDist i)[|B i d]

/-- The chance that an attempt passes when party `i` plays `B i`. -/
def pass (B : Fin T → Strategy R n D) : ℝ≥0∞ :=
  mean M.data fun d => ∫⁻ x, ENNReal.ofReal (M.acc d x) ∂M.playDist B d

/-- The chance that an attempt passes when all parties are honest. -/
def passHonest : ℝ≥0∞ := M.pass fun _ => honest

/-- The density of party `j`'s response `z` on a pass, given the data `d`, the other parties' states in `x` and `j`'s
key part `u`: the density of its piece `y = z - c u` times the chance of a pass when `j` holds `(u, y)`. -/
def passDensity (j : Fin T) (d : D) (x : Fin T → State R n) (u z : Vec R n) : ℝ :=
  M.pieceDensity j (z - M.mul d u) * M.acc d (update x j (u, z - M.mul d u))

/-- The error of a simulation `G` of party `j`'s accepted response when party `i` plays `B i`: the mean, over the data,
the states `x` and `j`'s key part `u`, of the squared Hellinger distance between the true density and `G d x`. The
simulation reads the data and `x`, and not `u`. The entry `x j` is a separate draw and not `j`'s state, which is
`(u, z - c u)`, so it gives the simulation coins and nothing more. -/
def simError (j : Fin T) (B : Fin T → Strategy R n D) (G : D → (Fin T → State R n) × Vec R n → ℝ) : ℝ≥0∞ :=
  mean M.data fun d => ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (M.passDensity j d x u z) (G d (x, z)))
    ∂volume ∂M.keyDist j ∂M.playDist B d

/-- A *key-free* proof with error `ε` for each accepted response, under free inputs. For each party `j` and each
allowed play in which `j` is honest, some simulation errs by at most `ε` times the chance of a pass. That chance is
counted for honest play or for the play at hand, whichever is larger, so both readings are covered. -/
def KeyFree (ε : ℝ) : Prop :=
  ∀ (j : Fin T) (B : Fin T → Strategy R n D), (∀ i, M.Allowed i (B i)) → B j = honest →
    ∃ G : D → (Fin T → State R n) × Vec R n → ℝ, (∀ d, Measurable (G d)) ∧
      M.simError j B G ≤ ENNReal.ofReal ε * max M.passHonest (M.pass B)

/-- The same under *checked inputs*: corrupt parties cannot choose what they feed the test, so the proof need only
cover honest play. -/
def KeyFreeChecked (ε : ℝ) : Prop :=
  ∀ j : Fin T, ∃ G : D → (Fin T → State R n) × Vec R n → ℝ, (∀ d, Measurable (G d)) ∧
    M.simError j (fun _ => honest) G ≤ ENNReal.ofReal ε * M.passHonest

/-- A *local* test: each party keeps or drops its state alone, and the attempt passes if all keep theirs. -/
def Local : Prop :=
  ∃ keep : Fin T → D → State R n → ℝ, (∀ j d, Measurable (keep j d) ∧ ∀ s, 0 ≤ keep j d s ∧ keep j d s ≤ 1) ∧
    ∀ d x, M.acc d x = ∏ j, keep j d (x j)

/-- The test is a chance, measurable in the states. -/
def TestOk : Prop := ∀ d, Measurable (M.acc d) ∧ ∀ x, 0 ≤ M.acc d x ∧ M.acc d x ≤ 1

/-- *Local pieces*: on each polynomial the pieces' variances are positive and sum to at most the nonce's. -/
def PiecesOk : Prop := (∀ r, 0 < M.width r) ∧ (∀ j r, 0 < M.share j r) ∧ ∀ r, ∑ j, M.share j r ≤ 1

/-- The challenge's squared entries sum to at least `n τ`, and it stretches no vector by more than `τ`. Both hold for
multiplication modulo `X^n + 1` by a polynomial with `τ` coefficients `±1` and the rest 0. -/
def ChallengesOk (τ : ℝ) : Prop :=
  ∀ d, n * τ ≤ ∑ a, ∑ b, M.chal d a b ^ 2 ∧
    ∀ v : Fin n → ℝ, ∑ b, (∑ a, M.chal d a b * v a) ^ 2 ≤ τ ^ 2 * ∑ a, v a ^ 2

/-- *Key parts are wide.* On polynomial `r` the shift `c u` has mean squared length `β_r = n τ spread² / width²` in
units of the nonce's width. The condition bounds the weighted geometric mean of `β_r / w_r` from below by `b₀²`. That
mean is at most the whole squared length `Σ β_r`, and equals it when `w_r` is polynomial `r`'s share of the sum. -/
def Wide (τ : ℝ) (w : Fin R → ℝ) (b₀ : ℝ) : Prop :=
  ∀ j, b₀ ^ 2 ≤ ∏ r, (n * τ * M.spread j r ^ 2 / M.width r ^ 2 / w r) ^ w r

end Model

/-- Weights on the polynomials: they sum to 1, and each is below `n / (2 τ)`. -/
def Weights (n τ : ℝ) (w : Fin R → ℝ) : Prop := (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧ ∀ r, 2 * τ * w r < n

/-- How deep the proof reaches into the tail of a standard normal cut at `K`: about `K + 1/K` deviations. -/
def level (K : ℝ) : ℝ := K + K / (K ^ 2 + 2)

/-- About one over the chance that a standard normal exceeds `K`. -/
def rarity (K : ℝ) : ℝ := (K + 1 / K) * √(2 * π) * exp (K ^ 2 / 2)

/-- What an error `ε` gains from ignoring the key parts beyond `K` deviations. -/
def gain (ε K : ℝ) : ℝ := √ε * (1 + √(rarity K))

/-- What the proof loses because the length of the shift, seen from a response, varies with the response. -/
def discount (n τ : ℝ) (w : Fin R → ℝ) : ℝ := ∏ r, (1 - 2 * τ * w r / n) ^ w r

/-- **The lower bound in closed form.** Let the proof be key-free with error `ε` under free inputs. Take any cut
`K > 0` with `x = gain ε K < 1`, and any `κ ≤ 2` up to `level K · √(discount · T) · b₀`. An attempt then passes with
chance at most `(e^(-κ) / (1 - x)²)^T`. Below the cap of 2, the largest `κ` gives
`1/p ≥ (1 - x)^(2T) exp(level K · √discount · T^1.5 b₀)`. -/
def LowerBound : Prop :=
  ∀ (T R n : ℕ) (D : Type) (M : Model T R n D) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ),
    M.TestOk → M.PiecesOk → 0 < τ → M.ChallengesOk τ → Weights n τ w → M.Wide τ w b₀ → 0 < ε → M.KeyFree ε →
    0 < K → gain ε K < 1 → 0 ≤ κ → κ ≤ 2 → κ ≤ level K * √(discount n τ w * T) * b₀ →
    M.passHonest ≤ ENNReal.ofReal ((exp (-κ) / (1 - gain ε K) ^ 2) ^ T)

/-- **Local tests need no free inputs.** If the test is local and the proof covers honest play alone, the bound holds
with `1 - T x` in place of one factor `(1 - x)^T`. -/
def LocalTests : Prop :=
  ∀ (T R n : ℕ) (D : Type) (M : Model T R n D) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ),
    M.Local → M.PiecesOk → 0 < τ → M.ChallengesOk τ → Weights n τ w → M.Wide τ w b₀ → 0 < ε → M.KeyFreeChecked ε →
    0 < K → gain ε K < 1 → T * gain ε K < 1 → 0 ≤ κ → κ ≤ 2 → κ ≤ level K * √(discount n τ w * T) * b₀ →
    M.passHonest ≤ ENNReal.ofReal ((exp (-κ) / (1 - gain ε K)) ^ T / (1 - T * gain ε K))

/-- **One constant for a range.** With 256 coefficients, challenges of weight 49, no polynomial weighed above 0.11 (so
ten or more polynomials) and an error of `2^-64`, a pass takes at least `exp(7.37 T^1.5 b₀)` attempts when
`0.02 ≤ b₀ √T ≤ 0.26`. -/
def OneConstant : Prop :=
  ∀ (T R : ℕ) (D : Type) (M : Model T R 256 D) (b₀ : ℝ) (w : Fin R → ℝ),
    M.TestOk → M.PiecesOk → M.ChallengesOk 49 → Weights 256 49 w → (∀ r, w r ≤ 0.11) → M.Wide 49 w b₀ →
    M.KeyFree (1 / 2 ^ 64) → 0.02 ≤ b₀ * √T → b₀ * √T ≤ 0.26 →
    M.passHonest ≤ ENNReal.ofReal (exp (-(7.37 * T * √T * b₀)))

/-! ## ML-DSA-65's numbers -/

/-- Multiplication by the polynomial `c` modulo `X^256 + 1`, as a matrix: entry `(a, b)` is the coefficient of `X^a` in
`c X^b`. -/
def negacyclic (c : Fin 256 → ℤ) : Matrix (Fin 256) (Fin 256) ℝ := fun a b =>
  if b ≤ a then (c (a - b) : ℝ) else -(c (a - b) : ℝ)

/-- Reference widths, a premise of the counts: 124,000 on the five polynomials that mask `c s₁` and a generous 24,500 on
the six that mask `c s₂`. A narrower nonce is the case of shares that sum to less than 1. -/
def width65 (r : Fin 11) : ℝ := if r.val < 5 then 124000 else 24500

/-- Pairs `(ρ₂, ρ₁)` of deviations on the `s₂` and `s₁` polynomials. They lie just under the curve on which the published
primal estimate for LWE (Alkim, Ducas, Pöppelmann and Schwabe, 2016, section 6.3) prices recovery of the secret as it
prices recovery of an ML-DSA-65 key (block size 624). They are an estimate, and enter only through `Hard`. -/
def curve : Fin 7 → ℝ × ℝ := ![(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)]

/-- The pair `(ρ₂, ρ₁)` lies on or above the line through each two neighbouring points, in logarithms. The slopes of
these lines rise, so this is the region on and above the broken line through the points, with both ends extended. -/
def Hard (ρ₂ ρ₁ : ℝ) : Prop :=
  ∀ i : Fin 6, (log (curve i.succ).2 - log (curve i.castSucc).2) * (log ρ₂ - log (curve i.castSucc).1) ≤
    (log ρ₁ - log (curve i.castSucc).2) * (log (curve i.succ).1 - log (curve i.castSucc).1)

/-- For each party, the geometric means of its key part's deviations over the two blocks form a hard pair. To read
hardness by geometric means is a heuristic. -/
def HardKeys (M : Model T 11 256 D) : Prop :=
  (∀ j r, 0 < M.spread j r) ∧
    ∀ j, Hard ((∏ r with 5 ≤ r.val, M.spread j r) ^ (1 / 6 : ℝ)) ((∏ r with r.val < 5, M.spread j r) ^ (1 / 5 : ℝ))

/-- **The same constant from the curve, for any widths.** Let the nonce have widths `σ₁` and `σ₂` on the two blocks, and
let `b₀` be at most the length of the shift of every hard pair. With hard key parts and an error of `2^-64`, a pass
takes at least `exp(7.37 T^1.5 b₀)` attempts when `0.02 ≤ b₀ √T ≤ 0.26`. -/
def AnyWidths : Prop :=
  ∀ (T : ℕ) (D : Type) (M : Model T 11 256 D) (σ₁ σ₂ b₀ : ℝ),
    M.TestOk → M.PiecesOk → M.ChallengesOk 49 → (∀ r, M.width r = if r.val < 5 then σ₁ else σ₂) → HardKeys M →
    (∀ ρ₂ ρ₁, 0 < ρ₂ → 0 < ρ₁ → Hard ρ₂ ρ₁ → b₀ ^ 2 ≤ 49 * (1280 * ρ₁ ^ 2 / σ₁ ^ 2 + 1536 * ρ₂ ^ 2 / σ₂ ^ 2)) →
    M.KeyFree (1 / 2 ^ 64) → 0.02 ≤ b₀ * √T → b₀ * √T ≤ 0.26 →
    M.passHonest ≤ ENNReal.ofReal (exp (-(7.37 * T * √T * b₀)))

/-- ML-DSA-65's setting with an opened commitment: eleven polynomials of 256 coefficients (five for `s₁` and six for
`s₂`), the reference widths, challenges with 49 coefficients `±1`
and hard key parts. -/
def Mldsa65 (M : Model T 11 256 D) : Prop :=
  M.TestOk ∧ M.PiecesOk ∧ M.width = width65 ∧ (∀ d, ∃ c, IsChallenge c ∧ M.chal d = negacyclic c) ∧ HardKeys M

/-- **ML-DSA-65's numbers**, with an opened commitment and the reference widths. Under a key-free proof with error
`2^-64`, an attempt passes with chance at most 1/66 at 9 parties, 1/1,500 at 13 and 1/60,000 at 17. -/
def AttemptsMldsa65 : Prop :=
  ∀ D : Type, (∀ M : Model 9 11 256 D, Mldsa65 M → M.KeyFree (1 / 2 ^ 64) → M.passHonest ≤ 1 / 66) ∧
    (∀ M : Model 13 11 256 D, Mldsa65 M → M.KeyFree (1 / 2 ^ 64) → M.passHonest ≤ 1 / 1500) ∧
    (∀ M : Model 17 11 256 D, Mldsa65 M → M.KeyFree (1 / 2 ^ 64) → M.passHonest ≤ 1 / 60000)

/-- **The same numbers for local tests**, when the proof covers honest play alone. -/
def AttemptsLocal : Prop :=
  ∀ D : Type, (∀ M : Model 9 11 256 D, Mldsa65 M → M.Local → M.KeyFreeChecked (1 / 2 ^ 64) → M.passHonest ≤ 1 / 66) ∧
    (∀ M : Model 13 11 256 D, Mldsa65 M → M.Local → M.KeyFreeChecked (1 / 2 ^ 64) → M.passHonest ≤ 1 / 1500) ∧
    (∀ M : Model 17 11 256 D, Mldsa65 M → M.Local → M.KeyFreeChecked (1 / 2 ^ 64) → M.passHonest ≤ 1 / 60000)

/-! ## Other measures of the error -/

/-- The integrand of the Hellinger divergence of order `a`. For probability densities it integrates to `(e^((a-1) Δ) - 1) / (a - 1)`, where `Δ`
is the Rényi divergence of order `a`. -/
def renyiTerm (a F G : ℝ) : ℝ := (F ^ a * G ^ (1 - a) - a * F + (a - 1) * G) / (a - 1)

/-- **The Hellinger error is the least.** At each point it is at most the absolute difference, the integrand of
relative entropy, and `renyiTerm a` for every order `a ≥ 1/2`. Where `G = 0 < F` the last two are infinite for
`a ≥ 1`. -/
def ErrorOrders : Prop :=
  ∀ F G : ℝ, 0 ≤ F → 0 ≤ G → hell F G ≤ |F - G| ∧ (0 < G → hell F G ≤ F * log (F / G) - F + G) ∧
    ∀ a, 1 / 2 ≤ a → a ≠ 1 → (0 < G ∨ a < 1) → hell F G ≤ renyiTerm a F G

end LowerBounds.Reject.Gauss
