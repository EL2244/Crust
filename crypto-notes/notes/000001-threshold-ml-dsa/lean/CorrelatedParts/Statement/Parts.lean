import Common.Tools.GaussTheta
import Common.Lattice
import Common.Ladder.Statement.Convolve
/-! # The parts: Lemma 1, Propositions 2 and 3, and the redraw

Values on the grid `2⁻¹⁰ ℤ` are written as integers, in steps of the grid, and variances are in squared steps. A dealer draws one common value `g` and
one own value `u i` for each party, and party `i` gets the part `g + u i`. The set `H` holds the parties whose parts stay hidden, and Lemma 1 is the name here
for the claim on their sum (`HiddenSum`). Draws are exact.
Proposition 2 is the name here for the claim on the shortest split (`Shortest`), and Proposition 3 is that of `proofs/correlated-parts.md`. Both are in the
linear model: values are vectors of a real inner product space, and a variance is a squared length. -/
noncomputable section
namespace CorrelatedParts
open Classical Common Finset Real
open scoped ENNReal

section Deal
variable {α : Type} [AddCommGroup α] {N : ℕ}
/-- The parts of `N` parties, for a common value from `p` and own values from `q`. -/
def split (N : ℕ) (p q : PMF α) : PMF (Fin N → α) := do
  let g ← p; let u ← indep fun _ : Fin N => q; pure fun i => g + u i
/-- The parts outside `H`, with zeros at the places of `H`. -/
def outside (H : Finset (Fin N)) (x : Fin N → α) : Fin N → α := fun j => if j ∈ H then 0 else x j
/-- The distribution of the hidden sum `∑ i ∈ H, x i`, given that the parts outside `H` are those of `y`. -/
def hidden (p q : PMF α) (H : Finset (Fin N)) (y : Fin N → α) : PMF α :=
  (given (split N p q) fun x => ∀ j ∉ H, x j = y j).map fun x => ∑ i ∈ H, x i
end Deal

/-- `ϑ(w)`, the error of Poisson summation at the variance `w`. -/
def ϑ (w : ℝ) : ℝ := Gauss.delta √w
/-- `κ'`, the variance of the common value given `f` parts. -/
def narrowed (f : ℕ) (κ v : ℝ) : ℝ := (1 / κ + f / v)⁻¹
/-- `ϱ²`, for `h` hidden parts beside `f` known ones. -/
def spread (h f : ℕ) (κ v : ℝ) : ℝ := h ^ 2 * narrowed f κ v + h * v
/-- `w`, the least variance at which the proof sums. -/
def least (N : ℕ) (κ v : ℝ) : ℝ := min (v / 2) (1 / κ + N / v)⁻¹
/-- The centre `h μ(y)`. -/
def centre {N : ℕ} (H : Finset (Fin N)) (κ v : ℝ) (y : Fin N → ℤ) : ℝ := #H * (narrowed #Hᶜ κ v / v * ∑ j ∈ Hᶜ, (y j : ℝ))
/-- Each of two distributions has at most `e^x` times the masses of the other. -/
def Within {β : Type} (x : ℝ) (p p' : PMF β) : Prop := RatioLe (.ofReal (exp x)) p p' ∧ RatioLe (.ofReal (exp x)) p' p

/-- **Lemma 1**, for one coefficient, each nonempty set `H` and each list of known parts. -/
def HiddenSum : Prop := ∀ (N : ℕ) (H : Finset (Fin N)) (κ v : ℝ) (y : Fin N → ℤ), H.Nonempty → 0 < κ → 0 < v → ϑ (least N κ v) ≤ 1 / 10 →
  Within (3 * #H * ϑ (least N κ v)) (hidden (gauss √κ) (gauss √v) H y) (gauss √(spread #H #Hᶜ κ v) (centre H κ v y))

/-- One draw of Deal: vectors of 2,816 coefficients, with the variances `κ.1` and `v.1` in the first part and `κ.2` and `v.2` in the second. -/
def deal (N : ℕ) (κ v : ℝ × ℝ) : PMF (Fin N → Pair) := split N (gauss₂ √κ.1 √κ.2) (gauss₂ √v.1 √v.2)
/-- The centres of all coefficients. -/
def centres {N : ℕ} (H : Finset (Fin N)) (κ v : ℝ × ℝ) (y : Fin N → Pair) : Vec 5 ℝ × Vec 6 ℝ :=
  (fun c => centre H κ.1 v.1 fun j => (y j).1 c, fun c => centre H κ.2 v.2 fun j => (y j).2 c)
/-- The smaller `w` of the two parts. -/
def least₂ (N : ℕ) (κ v : ℝ × ℝ) : ℝ := min (least N κ.1 v.1) (least N κ.2 v.2)
/-- All four variances are positive. -/
def Positive (κ v : ℝ × ℝ) : Prop := 0 < κ.1 ∧ 0 < κ.2 ∧ 0 < v.1 ∧ 0 < v.2
/-- **Lemma 1 on vectors.** Given the known parts, the coefficients of the hidden sum are independent, each with its distribution of Lemma 1. So the sum lies
within `e^(2816 · 3 h ϑ(w))` of a Gaussian vector. -/
def HiddenVector : Prop := ∀ (N : ℕ) (H : Finset (Fin N)) (κ v : ℝ × ℝ) (y : Fin N → Pair), H.Nonempty → Positive κ v →
  let s := hidden (gauss₂ √κ.1 √κ.2) (gauss₂ √v.1 √v.2) H y
  s = indep₂ (fun c => hidden (gauss √κ.1) (gauss √v.1) H fun j => (y j).1 c) (fun c => hidden (gauss √κ.2) (gauss √v.2) H fun j => (y j).2 c) ∧
  (ϑ (least₂ N κ v) ≤ 1 / 10 → Within (2816 * (3 * #H * ϑ (least₂ N κ v))) s
    (Ladder.gaussAt √(spread #H #Hᶜ κ.1 v.1) √(spread #H #Hᶜ κ.2 v.2) (centres H κ v y)))

/-! ## The linear model -/
section Linear
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The variance of `s` that linear prediction from the values `x i` with `i` in `C` leaves. -/
def missed (x : ι → E) (C : Set ι) (s : E) : ℝ := Metric.infDist s (Submodule.span ℝ (x '' C)) ^ 2
end Linear
/-- The number `x` of Proposition 2, and the split at which a part is shortest. -/
def root (h f : ℕ) : ℝ := √(((h + f : ℕ) - 1) * f / h)
def bestCommon (h f : ℕ) : ℝ := (1 + root h f) * (1 - root h f / ((h + f : ℕ) - 1)) / (h + f : ℕ) ^ 2
def bestPart (h f : ℕ) : ℝ := (1 + root h f) ^ 2 / (h + f : ℕ) ^ 2
/-- **Proposition 2.** In the linear model `ϱ²` is the variance of the sum of all parts that any `f` of them leave. Under `ϱ² = 1` no part is shorter than `bestPart`, and
for `h ≥ 2` and `f ≥ 1` a split with positive variances reaches it. No parts of any covariance have a smaller mean variance if each `f` of them leave their sum a variance of 1. -/
def Shortest : Prop := ∀ h f : ℕ, 1 ≤ h →
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ξ : Option (Fin (h + f)) → E) (κ v : ℝ) (C : Finset (Fin (h + f))),
    Orthonormal ℝ ξ → 0 < κ → 0 < v → #C = f → let x := fun i => √κ • ξ none + √v • ξ (some i)
    missed x C (∑ i, x i) = spread h f κ v) ∧
  (∀ κ v : ℝ, 0 < κ → 0 < v → spread h f κ v = 1 → bestPart h f ≤ κ + v) ∧
  (2 ≤ h → 1 ≤ f → let κ := bestCommon h f; let v := bestPart h f - κ; 0 < κ ∧ 0 < v ∧ spread h f κ v = 1) ∧
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : Fin (h + f) → E),
    (∀ C : Finset (Fin (h + f)), #C = f → 1 ≤ missed x C (∑ i, x i)) → bestPart h f ≤ (∑ i, ‖x i‖ ^ 2) / (h + f : ℕ)

/-- `π_γ`, the chance that a uniform set of `f` among `N` parties misses a given set of `γ`. -/
def misses (N f γ : ℕ) : ℝ := (N - γ).choose f / N.choose f
/-- **Proposition 3.** The values `ξ a` are uncorrelated, of unit variance and held by the sets `U a`, and party `i` tests the form `r i` in values that it holds. If each set
`C` of `f` parties leaves the sum of the other forms a variance of 1 under prediction from the values that its parties hold, the mean variance of the forms is at least
the least of `1/(N γ π_γ)`. For `2 f ≥ N - 1` this least value is `1/h`. -/
def Seeded : Prop := ∀ h f : ℕ, 1 ≤ h → let N := h + f; let bound (γ : ℕ) : ℝ := 1 / (N * γ * misses N f γ)
  (∀ (E A : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype A] (ξ : A → E) (U : A → Finset (Fin N)) (b : Fin N → A → ℝ) (m : ℝ),
    Orthonormal ℝ ξ → (∀ i a, i ∉ U a → b i a = 0) → let r := fun i => ∑ a, b i a • ξ a
    (∀ C : Finset (Fin N), #C = f → 1 ≤ missed ξ {a | ¬ Disjoint (U a) C} (∑ i ∈ Cᶜ, r i)) →
    (∀ γ ∈ Icc 1 h, m ≤ bound γ) → m ≤ (∑ i, ‖r i‖ ^ 2) / N) ∧
  (N ≤ 2 * f + 1 → bound 1 = 1 / h ∧ ∀ γ ∈ Icc 1 h, 1 / (h : ℝ) ≤ bound γ)

/-! ## The redraw -/
/-- The first of `n` draws from `p` that passes, or nothing. -/
def first {β : Type} (p : PMF β) (ok : β → Prop) : ℕ → PMF (Option β)
  | 0 => pure none
  | n + 1 => do let x ← p; if ok x then pure (some x) else first p ok n
/-- **All vectors are drawn again together.** A passing outcome has at most `1/π` times its mass under one draw, for the chance `π` that a draw passes, and at most `n` times
this mass. No other outcome is kept. -/
def Redraw : Prop := ∀ (β : Type) (p : PMF β) (ok : β → Prop) (n : ℕ) (x : β), let one := if ok x then p x else 0
  p.toOuterMeasure {z | ok z} * first p ok n (some x) ≤ one ∧ first p ok n (some x) ≤ n * one
end CorrelatedParts
