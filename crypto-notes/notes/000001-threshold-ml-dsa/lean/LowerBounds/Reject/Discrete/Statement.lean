import LowerBounds.Reject.Gauss.Statement
/-! # Local nonces on the integers: what key-free proofs cost in attempts

This is the model of `LowerBounds.Reject.Gauss.Statement` with vectors of integers, so that code can sample every
distribution in it. `T` parties sign. Party `j` holds a key part `u` with independent integer coefficients and a nonce
piece `y` with independent discrete Gaussian coefficients. Once the challenge `c` is known it offers the response
`z = y + c u`. A test of any kind passes or rejects the attempt, and a pass shows the responses. The security proof is
*key-free*: it produces an honest party's accepted response without its key part, with error `ε` for each accepted
response. The other `T - 1` parties are corrupt and have *free inputs*: after seeing the challenge, each may pick any
state that it could hold. A discrete Gaussian of *width* `s` gives the integer `x` a chance proportional to
`exp(-x² / 2s²)`. The claims limit such proofs. They break no scheme.

* `LowerBound`, for discrete Gaussian key parts: the continuous bound with the key part's variance `ρ²` replaced by
  `ρ² - σ²` for a free parameter `σ` (0.7 is a good choice), and with three corrections, `blur`, `drift` and `extra`. It
  also asks for pieces of width at least 3, challenges whose squared entries sum to `n τ` exactly, and `κ ≤ 3/2`.
* `AttemptsMldsa65`: with an opened commitment, so that a pass shows the responses on `s₁` and on `s₂`, at chosen reference
  widths, at `ε = 2^-64` and for discrete Gaussian key parts that an estimate calls as hard to recover as a whole
  ML-DSA-65 key, a pass takes at least 44 attempts at `T = 9`, 740 at `T = 13` and 20,000 at `T = 17`. The continuous
  model gives 66, 1,500 and 60,000. Key parts have one width on each block, at least 1.41, so the narrow ends of the
  curve of hard pairs are left out.
* `TiltBound`, for key parts whose coefficients behave well under exponential tilting, with `κ ≤ 2/3`. `StockTilt`:
  ML-DSA-65's own key distribution, uniform on `[-4, 4]`, behaves well.
* `AttemptsStockKeys`: for such key parts, under the same conditions but with any width up to `2^19` on `s₁`, a pass takes
  at least 40, 580 and 12,000 attempts, about `exp(4.7 T^1.5 b₀)` up to `T = 18`. This uses no estimate of hardness.

Both proofs add real noise to the response, which cannot raise the error. The first draws a key part in two steps, a
real Gaussian centre and then an integer near it, and weighs the centre. The second tilts the key part itself.

What lies outside. The model has no verifier, so widths are premises. A width is a budget: narrower nonces are covered,
and wider ones lower the counts. The data are independent of the states, so they hold neither the commitment nor the
public key, and a simulation whose responses depend on the public key is not covered. Neither are computational proofs,
key parts that depend on each other, fewer than `T - 1` corrupt parties, nonces on balls or boxes, keys screened at
generation, or challenges steered by the parties. If the commitment stays hidden, only the five polynomials on `s₁` show
and the counts are far smaller. With checked inputs the counts fail for a joint test (`Witness/Mldsa.lean`). The bounds
under honest play alone, `Gauss.LocalTests` and `LowerBounds.Reject.Checked`, are proved for real values only. -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open MeasureTheory ProbabilityTheory Real Function Common
open Gauss (hell Weights level rarity discount negacyclic Hard)
open scoped ENNReal

/-- A vector of `R` polynomials with `n` integer coefficients each. -/
abbrev Vec (R n : ℕ) := Fin R × Fin n → ℤ

/-- A party's state: its key part and its nonce piece. -/
abbrev State (R n : ℕ) := Vec R n × Vec R n

/-- The model. The data `d` are public: the challenge and whatever else the test and the simulation read. -/
structure Model (T R n : ℕ) (D : Type) where
  /-- The distribution of the public data. -/
  data : PMF D
  /-- The challenge under the data `d`, as an integer matrix that acts on each polynomial. -/
  chal : D → Matrix (Fin n) (Fin n) ℤ
  /-- The nonce's width on polynomial `r`. -/
  width : Fin R → ℝ
  /-- The width of party `j`'s nonce piece on polynomial `r`. -/
  piece : Fin T → Fin R → ℝ
  /-- The distribution of each coefficient of party `j`'s key part on polynomial `r`. -/
  key : Fin T → Fin R → PMF ℤ
  /-- The chance that the test passes, given the data and the states that the parties feed it. -/
  acc : D → (Fin T → State R n) → ℝ

/-- A corrupt party's strategy: after seeing the data `d`, it redraws honest states until one falls in `B d`. -/
abbrev Strategy (R n : ℕ) (D : Type) := D → Set (State R n)

variable {T R n : ℕ} {D : Type}

/-- An honest party keeps its first draw. -/
def honest : Strategy R n D := fun _ => Set.univ

/-- Independent centred discrete Gaussian coefficients, of width `s r` on polynomial `r`. -/
def gaussVec (n : ℕ) (s : Fin R → ℝ) : Measure (Vec R n) := Measure.pi fun rk => (gauss (s rk.1)).toMeasure

namespace Model
variable (M : Model T R n D)

/-- The challenge times a key part, polynomial by polynomial. -/
def mul (d : D) (u : Vec R n) : Vec R n := fun rk => ∑ k, M.chal d rk.2 k * u (rk.1, k)

/-- Party `j`'s key part: independent coefficients. -/
def keyDist (j : Fin T) : Measure (Vec R n) := Measure.pi fun rk => (M.key j rk.1).toMeasure

/-- The honest distribution of party `j`'s state: key part and piece are independent, also of the data. -/
def stateDist (j : Fin T) : Measure (State R n) := (M.keyDist j).prod (gaussVec n (M.piece j))

/-- *Free inputs*: any sets of positive chance are allowed. -/
def Allowed (j : Fin T) (B : Strategy R n D) : Prop := ∀ d, M.stateDist j (B d) ≠ 0

/-- The distribution of all parties' states when party `i` plays `B i`. The parties draw independently. -/
def playDist (B : Fin T → Strategy R n D) (d : D) : Measure (Fin T → State R n) :=
  Measure.pi fun i => (M.stateDist i)[|B i d]

/-- The chance that an attempt passes when party `i` plays `B i`. -/
def pass (B : Fin T → Strategy R n D) : ℝ≥0∞ :=
  mean M.data fun d => ∫⁻ x, ENNReal.ofReal (M.acc d x) ∂M.playDist B d

/-- The chance that an attempt passes when all parties are honest. -/
def passHonest : ℝ≥0∞ := M.pass fun _ => honest

/-- The chance that the test passes and party `j`'s response is `z`, given the data `d`, the other parties' states in `x`
and `j`'s key part `u`. -/
def passMass (j : Fin T) (d : D) (x : Fin T → State R n) (u z : Vec R n) : ℝ :=
  (gaussVec n (M.piece j)).real {z - M.mul d u} * M.acc d (update x j (u, z - M.mul d u))

/-- The error of a simulation `G` of party `j`'s accepted response when party `i` plays `B i`: the mean squared Hellinger
distance between the true masses and `G d x`. The simulation reads the data and `x`, and not `u`. The entry `x j` is a
separate draw and not `j`'s state. -/
def simError (j : Fin T) (B : Fin T → Strategy R n D) (G : D → (Fin T → State R n) → Vec R n → ℝ) : ℝ≥0∞ :=
  mean M.data fun d => ∫⁻ x, ∫⁻ u, ∑' z, ENNReal.ofReal (hell (M.passMass j d x u z) (G d x z))
    ∂M.keyDist j ∂M.playDist B d

/-- A *key-free* proof with error `ε` for each accepted response, under free inputs. The chance of a pass is counted
for honest play or for the play at hand, whichever is larger. -/
def KeyFree (ε : ℝ) : Prop :=
  ∀ (j : Fin T) (B : Fin T → Strategy R n D), (∀ i, M.Allowed i (B i)) → B j = honest →
    ∃ G, M.simError j B G ≤ ENNReal.ofReal ε * max M.passHonest (M.pass B)

/-- The same under *checked inputs*: the proof need only cover honest play. -/
def KeyFreeChecked (ε : ℝ) : Prop :=
  ∀ j : Fin T, ∃ G, M.simError j (fun _ => honest) G ≤ ENNReal.ofReal ε * M.passHonest

/-- The test is a chance. -/
def TestOk : Prop := ∀ d x, 0 ≤ M.acc d x ∧ M.acc d x ≤ 1

/-- *Local pieces*: each piece has width at least 3, and on each polynomial the squared widths sum to at most the
nonce's. -/
def PiecesOk : Prop := (∀ r, 0 < M.width r) ∧ (∀ j r, 3 ≤ M.piece j r) ∧ ∀ r, ∑ j, M.piece j r ^ 2 ≤ M.width r ^ 2

/-- The challenge's squared entries sum to `n τ`, and it stretches no vector by more than `τ`. -/
def ChallengesOk (τ : ℝ) : Prop :=
  ∀ d, ∑ a, ∑ b, (M.chal d a b : ℝ) ^ 2 = n * τ ∧
    ∀ v : Fin n → ℝ, ∑ b, (∑ a, M.chal d a b * v a) ^ 2 ≤ τ ^ 2 * ∑ a, v a ^ 2

/-- *Key parts are wide discrete Gaussians*, of width `ρ j r` at least `lo`, and the condition of the continuous model
holds with `ρ² - σ²` in the place of `ρ²`. -/
def Wide (ρ : Fin T → Fin R → ℝ) (τ σ lo : ℝ) (w : Fin R → ℝ) (b₀ : ℝ) : Prop :=
  ∀ j, (∀ r, M.key j r = gauss (ρ j r)) ∧ (∀ r, lo ≤ ρ j r) ∧
    b₀ ^ 2 ≤ ∏ r, (n * τ * (ρ j r ^ 2 - σ ^ 2) / M.width r ^ 2 / w r) ^ w r

/-- What the added noise and the integer step of the key part cost one party, in the exponent. -/
def extra (τ σ : ℝ) : ℝ := T * (1.7 * n * τ * σ ^ 2 + 7) * ∑ r, 1 / M.width r ^ 2 + R * n / 2 ^ 112

end Model

/-- The size of the ripple in the total weight of a discrete Gaussian of width `σ`, as its centre moves. -/
def ripple (σ : ℝ) : ℝ := exp (-2 * π ^ 2 * σ ^ 2)

/-- The factor by which the two-step draw of `N` coefficients may exceed the true key distribution. -/
def blur (N σ : ℝ) : ℝ := exp (2.1 * N * ripple σ)

/-- How many deviations the integer step may move the linear form that the proof weighs. -/
def drift (N σ lo : ℝ) : ℝ := 13 * ripple σ * σ ^ 2 * √(N / (lo ^ 2 - σ ^ 2))

/-- What an error `ε` gains from ignoring the key parts beyond `K` deviations. -/
def gain (ε K N σ : ℝ) : ℝ := √ε * (1 + √(rarity K * blur N σ))

/-- **The lower bound in closed form.** Take any `σ ≥ 1/2` with `2 σ² ≤ lo²` and `14 T σ² τ² ≤ width²`, a cut
`K` above the drift with `x = gain < 1`, and any `κ ≤ 3/2` up to `level K · (1 - drift / K) · √(discount · T) · b₀`. An
attempt then passes with chance at most `(e^(extra - κ) / (1 - x)²)^T`. -/
def LowerBound : Prop :=
  ∀ (T R n : ℕ) (D : Type) (M : Model T R n D) (ρ : Fin T → Fin R → ℝ) (τ σ lo ε b₀ K κ : ℝ) (w : Fin R → ℝ),
    M.TestOk → M.PiecesOk → 0 < τ → M.ChallengesOk τ → Weights n τ w → 0 < lo → M.Wide ρ τ σ lo w b₀ → 0 < ε →
    M.KeyFree ε → 1 / 2 ≤ σ → 2 * σ ^ 2 ≤ lo ^ 2 → (∀ r, 14 * T * σ ^ 2 * τ ^ 2 ≤ M.width r ^ 2) →
    drift (R * n) σ lo < K → gain ε K (R * n) σ < 1 → 0 ≤ κ → κ ≤ 3 / 2 →
    κ ≤ level K * (1 - drift (R * n) σ lo / K) * √(discount n τ w * T) * b₀ →
    M.passHonest ≤ ENNReal.ofReal ((exp (M.extra τ σ - κ) / (1 - gain ε K (R * n) σ) ^ 2) ^ T)

/-- ML-DSA-65's setting with an opened commitment: eleven polynomials of 256 coefficients (five for `s₁` and six for `s₂`)
and challenges with 49 coefficients `±1`. The widths are premises: `σ₁` on the first block, and the reference width 24,500
on the second. -/
def Mldsa65 (σ₁ : ℝ) (M : Model T 11 256 D) : Prop :=
  M.TestOk ∧ M.PiecesOk ∧ (M.width = fun r => if r.val < 5 then σ₁ else 24500) ∧
    ∀ d, ∃ c, IsChallenge c ∧ ∀ a b, (M.chal d a b : ℝ) = negacyclic c a b

/-- Each party's key part is a discrete Gaussian with one width `ρ₁` on the five `s₁` polynomials and one width `ρ₂` on the
six `s₂` polynomials. Both are at least 1.41, about the deviation of a uniform value on `[-2, 2]`, and the pair is hard
by the estimate behind `Hard`. -/
def HardKeys (M : Model T 11 256 D) : Prop :=
  ∀ j, ∃ ρ₁ ρ₂, 1.41 ≤ ρ₁ ∧ 1.41 ≤ ρ₂ ∧ Hard ρ₂ ρ₁ ∧ ∀ r, M.key j r = gauss (if r.val < 5 then ρ₁ else ρ₂)

/-- **Hard discrete Gaussian key parts**, with an opened commitment and the reference widths 124,000 and 24,500. Under a
key-free proof with error `2^-64` and free inputs, an attempt passes with chance at most 1/44 at 9 parties, 1/740 at 13
and 1/20,000 at 17. -/
def AttemptsMldsa65 : Prop :=
  ∀ D : Type,
    (∀ M : Model 9 11 256 D, Mldsa65 124000 M → HardKeys M → M.KeyFree (1 / 2 ^ 64) → M.passHonest ≤ 1 / 44) ∧
    (∀ M : Model 13 11 256 D, Mldsa65 124000 M → HardKeys M → M.KeyFree (1 / 2 ^ 64) → M.passHonest ≤ 1 / 740) ∧
    (∀ M : Model 17 11 256 D, Mldsa65 124000 M → HardKeys M → M.KeyFree (1 / 2 ^ 64) → M.passHonest ≤ 1 / 20000)

/-! ## Key parts that are not Gaussian -/

/-- A distribution on the integers that behaves well under exponential tilting. Its moment generating function `m` is
finite. The first inequality holds when the variance under every tilt is at most `ρ²`, with `g t` the mean under the tilt
`t`. That mean has the sign of `t`, and falls short of `ρ² t` by at most `c ρ⁴ t³`. So `ρ²` is the variance, and no tilt
may raise it. Some distributions fail this, and only `StockTilt` is proved. -/
def Tilt (χ : PMF ℤ) (ρ c : ℝ) : Prop :=
  ∃ m g : ℝ → ℝ, (∀ t, 0 < m t ∧ mean χ (fun u => ENNReal.ofReal (exp (t * u))) = ENNReal.ofReal (m t)) ∧
    (∀ t h, m (t + h) ≤ m t * exp (h * g t + ρ ^ 2 * h ^ 2 / 2)) ∧
    ∀ t, 0 ≤ t * g t ∧ ρ ^ 2 * t ^ 2 - c * ρ ^ 4 * t ^ 4 ≤ t * g t

/-- **ML-DSA-65's key distribution behaves well**: a uniform value on `[-4, 4]` has variance 20/3, and `c = 0.205` serves. -/
def StockTilt : Prop := Tilt (interval (-4) 8) √(20 / 3) 0.205

/-- The mean squared length of the shift on polynomial `r`, in units of the nonce's width. -/
def Model.shiftSq (M : Model T R n D) (τ : ℝ) (ρ : Fin R → ℝ) (r : Fin R) : ℝ := n * τ * ρ r ^ 2 / M.width r ^ 2

/-- What one party keeps at most: the main term, near `e^(-κ)`, a term for the tails being lighter than a Gaussian's,
and a term for the square of the shift. -/
def Model.keeps (M : Model T R n D) (τ c l κ : ℝ) (ρ w : Fin R → ℝ) : ℝ :=
  (exp (-κ + 9 / 32 * κ * (1 / discount n τ w - 1) + 3 * T * ∑ r, 1 / M.width r ^ 2) +
    4.67 * c * l ^ 3 / n * ∑ r, w r ^ 2 * √(27 / 8 * T * M.shiftSq τ ρ r / w r) +
    (exp (0.87 * T * ∑ r, M.shiftSq τ ρ r) - 1)) * exp (R * n / 2 ^ 112)

/-- **The lower bound for key parts that tilt well.** Let every coefficient on polynomial `r` tilt well with the constants
`ρ r` and `c`, and let each column of the challenge have squared length at most `τ`. Take a tilt of `l` deviations with
`x = √ε (1 + e^(l²/2)) < 1`, and any `κ ≤ 2/3` up to `l · discount · √T · b₀`. An attempt then passes with chance at most
`(keeps / (1 - x)²)^T`. -/
def TiltBound : Prop :=
  ∀ (T R n : ℕ) (D : Type) (M : Model T R n D) (τ c ε b₀ l κ : ℝ) (ρ w : Fin R → ℝ),
    M.TestOk → M.PiecesOk → 0 < τ → M.ChallengesOk τ → (∀ d b, ∑ a, (M.chal d a b : ℝ) ^ 2 ≤ τ) → Weights n τ w →
    (∀ r, 0 < w r) → (∀ r, 0 < ρ r) → 0 ≤ c → (∀ j r, Tilt (M.key j r) (ρ r) c) →
    b₀ ^ 2 ≤ ∏ r, (M.shiftSq τ ρ r / w r) ^ w r → (∀ r, 57 * T * ρ r ^ 2 * τ ^ 2 ≤ M.width r ^ 2) → 0 < ε →
    M.KeyFree ε → 0 < l → √ε * (1 + exp (l ^ 2 / 2)) < 1 → 0 < κ → κ ≤ 2 / 3 → κ ≤ l * discount n τ w * √T * b₀ →
    M.passHonest ≤ ENNReal.ofReal ((M.keeps τ c l κ ρ w / (1 - √ε * (1 + exp (l ^ 2 / 2))) ^ 2) ^ T)

/-- Every coefficient of every key part is uniform on `[-4, 4]`, as in an ML-DSA-65 key. -/
def StockKeys (M : Model T 11 256 D) : Prop := ∀ j r, M.key j r = interval (-4) 8

/-- **Stock key parts**, with an opened commitment, any width up to `γ₁ = 2^19` on `s₁` and the reference width 24,500 on
`s₂`. Under a key-free proof with error `2^-64` and free inputs, an attempt passes with chance at most 1/40 at 9 parties,
1/580 at 13 and 1/12,000 at 17. The width on `s₂` carries nearly all of the bound. Each part is drawn like a stock key,
so the summed key is wider. -/
def AttemptsStockKeys : Prop :=
  ∀ D : Type,
    (∀ M : Model 9 11 256 D, Mldsa65 (2 ^ 19) M → StockKeys M → M.KeyFree (1 / 2 ^ 64) → M.passHonest ≤ 1 / 40) ∧
    (∀ M : Model 13 11 256 D, Mldsa65 (2 ^ 19) M → StockKeys M → M.KeyFree (1 / 2 ^ 64) → M.passHonest ≤ 1 / 580) ∧
    (∀ M : Model 17 11 256 D, Mldsa65 (2 ^ 19) M → StockKeys M → M.KeyFree (1 / 2 ^ 64) → M.passHonest ≤ 1 / 12000)

end LowerBounds.Reject.Discrete
