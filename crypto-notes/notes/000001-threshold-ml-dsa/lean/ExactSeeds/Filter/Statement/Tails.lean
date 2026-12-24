import ExactSeeds.Filter.Statement.Hole
/-! # The key test, the rates and a typical hash

A key passes a test on
the sizes of its coefficients. For such a key a coefficient of `c s` is seldom large (`OneCoefficient`). A hash is *typical* if two means over its
challenges are small, and a random function is typical (`RandomTypical`).

`OneCoefficient` rests on a bound on sums of independent bits. This bound is no premise: the claim has the constant 0.4689, where `σ² ≥ 7`. All rows meet
this. The figures of `table` come from `Row.bound`. No claim gives the exact largest mean over the polynomials that meet the cap, and
`RandomTypical` takes any such figure as a premise. -/
noncomputable section
namespace ExactSeeds.Filter
open Classical Finset Common
open scoped BigOperators

/-! ## The key test -/

/-- A row: the radius, the reals `t` and `υ`, the cap, and the form. With `both` the low part has a hole too and the test reads all eleven
polynomials. Else the nonce alone has one, and the test reads the five of `s₁`. -/
structure Row where (r : ℕ) (t υ : ℝ) (cap : ℕ) (both : Bool)
namespace Row
variable (ρ : Row)
/-- The weight `w_v`. -/
def weight (v : ℕ) : ℕ := ⌈1024 * Real.logb 2 (1 + ρ.υ * Real.cosh (ρ.t * v))⌉₊
/-- Polynomial `j` of `s` is short and meets the cap. -/
def Meets {n : ℕ} (s : Vec n ℤ) (j : Fin n) : Prop :=
  (∀ k, |s (finProdFinEquiv (j, k))| ≤ 4) ∧ ∑ k, ρ.weight (s (finProdFinEquiv (j, k))).natAbs ≤ ρ.cap
/-- The key passes the test. -/
def Passes (s : Pair) : Prop := (∀ j, ρ.Meets s.1 j) ∧ size s.2 ≤ 4 ∧ (ρ.both → ∀ j, ρ.Meets s.2 j)
/-- `π_key`, the share of the standard's keys that pass. -/
def share : ℝ := (Stock.key.toOuterMeasure {s | ρ.Passes s}).toReal
/-- `p_v`. -/
def p (v : ℕ) : ℝ := ρ.υ * Real.cosh (ρ.t * v) / (1 + ρ.υ * Real.cosh (ρ.t * v))
/-- `σ² = 256 min p_v (1 - p_v)`. -/
def variance : ℝ := 256 * (range 5).inf' (nonempty_range_iff.2 (by decide)) fun v => ρ.p v * (1 - ρ.p v)
/-- `A_g`. -/
def peak (g : ℤ → ℝ) : ℝ := (range 197).sup' (nonempty_range_iff.2 (by decide)) fun e => (g e + g (-e)) / (2 * Real.cosh (ρ.t * e))
/-- The bound of `OneCoefficient`. -/
def bound (g : ℤ → ℝ) : ℝ :=
  ρ.peak g * 2 ^ ((ρ.cap : ℝ) / 1024) * (ρ.υ ^ 49)⁻¹ * (Nat.choose 256 49 : ℝ)⁻¹ * (0.4689 / √ρ.variance)
end Row

/-- **One coefficient.** For a uniform challenge with 49 coefficients `±1` and a polynomial that meets the cap, each place of `c s` has this bound. -/
def OneCoefficient : Prop := ∀ (ρ : Row) (n : ℕ) (s : Vec n ℤ) (i : Fin (n * 256)) (g : ℤ → ℝ), 0 < ρ.υ → 7 ≤ ρ.variance →
  ρ.Meets s i.divNat → (∀ e, 0 ≤ g e) → 𝔼 c ∈ Ball, g (scale c s i) ≤ ρ.bound g
/-- For a convex `g` the mean rises if coefficients of `s` grow in size. -/
def Rises : Prop := ∀ (n : ℕ) (s s' : Vec n ℤ) (i : Fin (n * 256)) (g : ℤ → ℝ), (∀ e, 2 * g e ≤ g (e - 1) + g (e + 1)) →
  (∀ k, |s k| ≤ |s' k|) → 𝔼 c ∈ Ball, g (scale c s i) ≤ 𝔼 c ∈ Ball, g (scale c s' i)

/-! ## Rates in the middle run -/

/-- The chance of an event in the middle run, where the nonce is uniform on all of `Y` and `w` is uniform. -/
def odds (E : Vec 5 ℤ × Vec 6 Fq → Prop) : ℝ := (middleDraw.toOuterMeasure {d | E d}).toReal
/-- No place is refused. -/
def AllPass {n : ℕ} (l : Leak n) : Prop := ∀ i, ¬ Refused (l i)
/-- `a₀`, the chance that all places pass. -/
def a0 : ℝ := (16 * 523383 / q) ^ 1536 * (1048183 / 1048576) ^ 1280
section Rates
variable (σ : Slots) (ρ : Row)
/-- The event `𝒦`: no place of the nonce lies in the hole, and with both holes the attempt is kept. -/
def Stays (d : Vec 5 ℤ × Vec 6 Fq) : Prop := (∀ i, ¬ HoleY ρ.r (d.1 i)) ∧ (ρ.both → Kept σ.low ρ.r d.2)
/-- `ϰ`, its chance. -/
def stays : ℝ := odds (Stays σ ρ)
/-- `a_w`: with both holes, the chance that all places of the low part pass, given `𝒦` and at shifts 0. -/
def aW : ℝ := if ρ.both then odds (fun d => Stays σ ρ d ∧ AllPass (leakW d.2 0)) / stays σ ρ else (16 * 523383 / q) ^ 1536
/-- `a_y`: the chance that all places of the nonce pass and neither of its parts overflows, given `𝒦` and at shifts 0. -/
def aY : ℝ := odds (fun d => Stays σ ρ d ∧ σ.ClearY (leakY d.1 0)) / stays σ ρ
/-- `X_w`, which is 0 with the hole in the nonce alone. -/
def XW (s : Pair) (c : Chal) : ℝ := if ρ.both then (∑ k, x ρ.r (scale c s.2 k) : ℤ) / (523383 * (1 - σ.delta)) else 0
/-- `X_y`. -/
def XY (s : Pair) (c : Chal) : ℝ := (∑ i, x ρ.r (-scale c s.1 i) : ℤ) / (1048183 * (1 - σ.delta))
/-- `Φ`, at `α = 256`. -/
def Phi (s : Pair) (c : Chal) : ℝ :=
  (1 - aW σ ρ) * (Real.exp (256 * aW σ ρ * XW σ ρ s c / (1 - aW σ ρ)) - 1) +
    aW σ ρ * (1 - aY σ ρ) * (Real.exp (256 * aY σ ρ * XY σ ρ s c / (1 - aY σ ρ)) - 1)
/-- The challenge of `μ` and `w₁`. -/
def challenge (H : Bytes → Out) (mu : Bytes) (w1 : Tops) : Chal := sampleInBall (H (take 48 (H (mu ++ w1Encode w1))))
/-- **A typical hash:** for each key that passes and each `μ`, the means over a uniform `w₁` are at most `α Λ` and `δ'`. The two figures are free. -/
def Typical (Λ δ' : ℝ) (H : Bytes → Out) : Prop := ∀ s, ρ.Passes s → ∀ mu : Dig,
  𝔼 w1, Phi σ ρ s (challenge H (List.ofFn mu) w1) ≤ 256 * Λ ∧
  𝔼 w1, (XW σ ρ s (challenge H (List.ofFn mu) w1) + XY σ ρ s (challenge H (List.ofFn mu) w1)) ≤ δ'
/-- What `RandomTypical` asks of the figures. On a uniform challenge the two means are at most the figures over 1.01, and no answer of SampleInBall
gives more than `2^103` times these. -/
def Room (Λ δ' : ℝ) : Prop := ∀ s, ρ.Passes s →
  𝔼 c ∈ Ball, Phi σ ρ s c ≤ 256 * Λ / 1.01 ∧ 𝔼 c ∈ Ball, (XW σ ρ s c + XY σ ρ s c) ≤ δ' / 1.01 ∧
  ∀ o, 0 ≤ Phi σ ρ s (sampleInBall o) ∧ Phi σ ρ s (sampleInBall o) ≤ 2 ^ 103 * (256 * Λ / 1.01) ∧
    XW σ ρ s (sampleInBall o) + XY σ ρ s (sampleInBall o) ≤ 2 ^ 103 * (δ' / 1.01)
end Rates

/-- The rates in closed form. All factors are rational for a sorting by a tree. -/
def Rates : Prop := ∀ (σ : Slots) (ρ : Row), ρ.r ≤ 196 →
  let r : ℝ := ρ.r
  let kW : ℝ := if ρ.both then (16 * (523776 - 2 * r) / q) ^ 1536 * (1 - σ.low.rate ((1024 - 2 * r) / (523776 - 2 * r))) else 1
  let kY : ℝ := (1 - 2 * r / 1048576) ^ 1280
  odds (fun d => AllPass (leakW d.2 0) ∧ AllPass (leakY d.1 0)) = a0 ∧ a0 < 0.195356 ∧ stays σ ρ = kW * kY ∧
  (ρ.both → aW σ ρ * stays σ ρ = (16 * 523383 / q) ^ 1536 * (1 - σ.low.rate (631 / 523383)) * kY) ∧
  aY σ ρ * stays σ ρ = kW * ((1048183 / 1048576) ^ 1280 * (1 - σ.kept.rate (631 / 1048183)) * (1 - σ.fresh.rate (631 / 1048183)))
/-- **A random function is typical.** Let `D` be any finite set of inputs that holds all strings of 48 bytes and all pairs of `μ` and `w₁`. A function with uniform
values on `D`, and any values elsewhere, is typical but for a chance of `2^(-2^260)`. -/
def RandomTypical : Prop := ∀ (σ : Slots) (ρ : Row) (Λ δ' : ℝ) (D : Finset Bytes) (H₀ : Bytes → Out), σ.delta < 1 → Room σ ρ Λ δ' →
  (∀ c : Seed, List.ofFn c ∈ D) → (∀ (mu : Dig) (w1 : Tops), List.ofFn mu ++ w1Encode w1 ∈ D) →
  (unif (D → Out)).toOuterMeasure {T | ¬ Typical σ ρ Λ δ' fun y => if h : y ∈ D then T ⟨y, h⟩ else H₀ y} ≤ (2 ^ 2 ^ 260)⁻¹

/-! ## The rows -/

/-- A printed row: weights, the share of keys, `log₂ δ'` and `log₂ Λ` by `Row.bound`, and `log₂` of the count `Q_s` of attempts that take a message, up to
which `exp(Q_s Λ) ≤ 2`. -/
structure Printed where (row : Row) (weights : List ℕ) (share logDelta logLambda : ℝ) (oneBit : ℕ)
/-- Five rows with both holes, and two rows for the hole in the nonce alone. -/
def table : List Printed :=
  [⟨⟨32, 0.94, 0.0302, 87492, true⟩, [44, 65, 143, 335, 739], 0.99, -77.4, -78.3, 77⟩,
   ⟨⟨40, 0.78, 0.0498, 85638, true⟩, [72, 95, 173, 343, 662], 0.99, -67.6, -68.3, 67⟩,
   ⟨⟨44, 0.74, 0.0550, 83632, true⟩, [80, 102, 177, 337, 631], 0.99, -63.2, -63.8, 63⟩,
   ⟨⟨48, 0.68, 0.0672, 84654, true⟩, [97, 119, 193, 345, 612], 0.99, -59.3, -58.4, 57⟩,
   ⟨⟨48, 0.68, 0.0672, 82209, true⟩, [97, 119, 193, 345, 612], 0.90, -61.7, -60.8, 60⟩,
   ⟨⟨40, 0.78, 0.0498, 84759, false⟩, [72, 95, 173, 343, 662], 0.99, -70.2, -71.3, 70⟩,
   ⟨⟨44, 0.74, 0.0550, 82813, false⟩, [80, 102, 177, 337, 631], 0.99, -65.8, -66.7, 66⟩]
/-- Each row has its printed weights and share of keys, and meets the premise on `σ²`. -/
def KeyRows : Prop := ∀ P ∈ table, (List.range 5).map P.row.weight = P.weights ∧ P.share ≤ P.row.share ∧ 7 ≤ P.row.variance
/-- At the design's slots each row meets the premise `Room` at its printed figures, loses one bit no earlier than printed, and has
`ϰ ≥ 0.671` (0.898 with the hole in the nonce alone), `a₀/(ϰ - a₀) < 1/2` and `ϰ (2 - a₀) - 1 > 0.21`. -/
def TailRows : Prop := ∀ P ∈ table, Room design P.row (2 ^ P.logLambda) (2 ^ P.logDelta) ∧
  Real.exp (2 ^ P.oneBit * 2 ^ P.logLambda) ≤ 2 ∧ (if P.row.both then 0.671 else 0.898) ≤ stays design P.row ∧
  a0 / (stays design P.row - a0) < 1 / 2 ∧ 0.21 < stays design P.row * (2 - a0) - 1
/-- The printed rates, to three digits: attempts kept (in the middle run), `a_w`, `a_y` and their product, and the chance of a pass with the hole in
the nonce alone. -/
def RateRows : Prop :=
  (∀ P ∈ [(32, 0.829, 0.381, 0.669, 0.255), (40, 0.791, 0.399, 0.682, 0.272), (44, 0.772, 0.409, 0.689, 0.282),
      ((48 : ℕ), (0.754 : ℝ), (0.418 : ℝ), (0.696 : ℝ), (0.291 : ℝ))], ∀ ρ : Row, ρ.r = P.1 → ρ.both = true →
    |odds (fun d => Kept design.low ρ.r d.2) - P.2.1| ≤ 0.0005 ∧ |aW design ρ - P.2.2.1| ≤ 0.0005 ∧
      |aY design ρ - P.2.2.2.1| ≤ 0.0005 ∧ |aW design ρ * aY design ρ - P.2.2.2.2| ≤ 0.0005) ∧
  ∀ P ∈ [(40, 0.215), ((44 : ℕ), (0.218 : ℝ))], ∀ ρ : Row, ρ.r = P.1 → ρ.both = false → |aW design ρ * aY design ρ - P.2| ≤ 0.0005
end ExactSeeds.Filter
