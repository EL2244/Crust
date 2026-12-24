import Moulin.Statement.Size
import Moulin.Statement.Rejection
/-! # What one honest dither does

An honest party adds a wide Gaussian dither to its share of the nonce before it rounds. The proof splits that dither in
two. One part is a real normal vector `ε`, which the rejection theorem adds to the nonce `x`. The rest is wide enough to
smooth the lattice of `A`, so the party's piece `w` of the commitment is uniform and its rounding error is uniform, and the
lifted nonce depends on `x` through `x + ε` alone. All of this holds up to one factor for each attempt, under `exp(2^-87.4)`.

*Scope.* The claims cover one attempt, in the direction that a bound on forgery needs, at the two parameter rows with the
whole dither at one party. Factors multiply over attempts, to `exp(2^-27.4)` at `2^60`, so they give no small distance. Narrower
dithers, a dither split among several parties, the rows of the lopsided key and the wide masks are not covered. The matrix
`A` is uniform. This stands for ExpandA only with a random oracle, and the share of bad matrices is paid for each seed that
is tried. -/
noncomputable section
namespace Moulin.Dither
open Classical Common MeasureTheory Real
open Rejection (RealPair noise real)
open scoped ENNReal

/-- The normal density of deviation `s`. -/
def density (s t : ℝ) : ℝ := exp (-t ^ 2 / (2 * s ^ 2)) / (s * √(2 * π))
/-- The deviation of the chain `d`, in units of `1/P`. -/
def deviation (d : ℕ × ℕ) : ℝ := Sampler.spread 13.2 (Sampler.weights d.1 d.2)
/-- The factor of one wide value, made of at most 21 draws from the table. -/
def draws : ℝ := (1 + 2 ^ (-104.04 : ℝ)) ^ 21 * (1 + 2 ^ (-104.61 : ℝ)) ^ 20
/-- The factor of one attempt. -/
def factor : ℝ := draws ^ 2816 * (1 + 1 / 2 ^ 240)
/-- **The sampler.** At each point a dither is at most `draws` times the normal density of its deviation. -/
def SamplerFactor : Prop := (∀ k : Size, ∀ d ∈ [k.row.d₁, k.row.d₂], ∀ z : ℤ,
  Sampler.wide d z ≤ .ofReal (draws * density (deviation d) z)) ∧ factor ≤ exp (2 ^ (-87.4 : ℝ))

/-- The product of normal densities around `μ`, with the deviation `s₁` on the first part and `s₂` on the second. -/
def normalAt (s₁ s₂ : ℝ) (μ : RealPair) (y : Pair) : ℝ≥0∞ :=
  (∏ i, .ofReal (density s₁ (y.1 i - μ.1 i))) * ∏ i, .ofReal (density s₂ (y.2 i - μ.2 i))
/-- From the deviations `f` on, each coset of the lattice of `(A | I)` has the mass `q^-1536` within a relative `2^-240`. -/
def Smooth (f : ℝ × ℝ) (A : Mat) : Prop := ∀ s₁ ≥ f.1, ∀ s₂ ≥ f.2, ∀ μ w,
  let mass := (q : ℝ≥0∞) ^ 1536 * ∑' y, if image A y = w then normalAt s₁ s₂ μ y else 0
  .ofReal (1 - 1 / 2 ^ 240) ≤ mass ∧ mass ≤ .ofReal (1 + 1 / 2 ^ 240)
/-- The deviations from which the lattice is smooth, in units of the lifted nonce. -/
def floors : Size → ℝ × ℝ | .small => (9182, 1193) | .large => (9716, 1050)
/-- What is left of the chain `d` once `ε` is split off, in units of the lifted nonce. -/
def rest (d : ℕ × ℕ) (Λ : ℕ) : ℝ := √((deviation d / P) ^ 2 - (q * Λ / P * √(variance / 160)) ^ 2)
/-- **Smoothing.** All matrices but a fraction `2^-200` are smooth, and the rest of the dither lies above the floors. -/
def Smoothing : Prop := ∀ k : Size, (unif Mat).toOuterMeasure {A | ¬ Smooth (floors k) A} ≤ .ofReal (1 / 2 ^ 200) ∧
  (floors k).1 ≤ rest k.row.d₁ k.lift₁ ∧ (floors k).2 ≤ rest k.row.d₂ k.lift₂

/-- The discrete Gaussian around a real centre. -/
def gaussAt (s₁ s₂ : ℝ) (μ : RealPair) : PMF Pair :=
  do pure (← each _ fun i => gauss s₁ (μ.1 i), ← each _ fun i => gauss s₂ (μ.2 i))
/-- The centre of the lifted nonce, for the real vector `x`, the other holders' shares `a` and the rounding error `e`. -/
def centre (k : Size) (x : RealPair) (a e : Vec 5 Fp × Vec 6 Fp) : RealPair :=
  (fun i => (q * (k.lift₁ * x.1 i + (-(k.lift₁ * a.1 i)).val) + (e.1 i).valMinAbs) / P,
    fun i => (q * (k.lift₂ * x.2 i + (-(k.lift₂ * a.2 i)).val) + (e.2 i).valMinAbs) / P)
/-- The honest party's lifted share before its reduction modulo `q`, on the coset of `w` and given `x + ε`. It is a step of
the proof, which no simulator draws. -/
def lifted (k : Size) (A : Mat) (x : RealPair) (a e : Vec 5 Fp × Vec 6 Fp) (w : Vec 6 Fq) : PMF Pair :=
  given (gaussAt (rest k.row.d₁ k.lift₁) (rest k.row.d₂ k.lift₂) (centre k x a e)) (image A · = w)
/-- The honest party holds `x - a`. `F` reads its rounding error and its lifted share, which fixes its piece `w`. -/
def Splits (k : Size) (A : Mat) : Prop := ∀ (x : Pair) (a : Vec 5 Fp × Vec 6 Fp) (F : Pair → Vec 5 Fq × Vec 6 Fq → ℝ≥0∞),
  let X := modP x - a
  mean k.dither (fun d => F (fun i => residue k.lift₁ (X.1 i) (d.1 i), fun i => residue k.lift₂ (X.2 i) (d.2 i))
      (liftVec k.lift₁ X.1 d.1, liftVec k.lift₂ X.2 d.2)) ≤
    .ofReal factor * mean (unif (Vec 5 Fp × Vec 6 Fp)) fun e => mean (unif (Vec 6 Fq)) fun w =>
      ∑' y, (∫⁻ ε, lifted k A (real x + ε) a e w y ∂noise) *
        F (fun i => (e.1 i).valMinAbs, fun i => (e.2 i).valMinAbs) (modq y.1, modq y.2)
/-- A uniform `w` with the lifted share on its coset is at most a factor near 1 times as likely as a plain discrete Gaussian at
the full deviation, which a simulator draws before it sets `w`. -/
def Drawn (k : Size) (A : Mat) : Prop := ∀ (x : RealPair) a e w y,
  unif (Vec 6 Fq) w * ∫⁻ ε, lifted k A (x + ε) a e w y ∂noise ≤ .ofReal ((1 + 1 / 2 ^ 240) / (1 - 1 / 2 ^ 240)) *
    gaussAt (deviation k.row.d₁ / P) (deviation k.row.d₂ / P) (centre k x a e) y
/-- **The split.** For all matrices but a fraction `2^-200`, each event is at most `factor` times as likely as under a uniform
rounding error, a uniform `w`, and a lifted share drawn from `x + ε` on the coset of `w`. -/
def Split : Prop := ∀ k, (unif Mat).toOuterMeasure {A | ¬ (Splits k A ∧ Drawn k A)} ≤ .ofReal (1 / 2 ^ 200)
/-- **The shift.** Moving the lifted share by an integer vector `v`, such as `c s`, is the same as moving the nonce by
`2 g v/(1 - 1/P)`. So the response depends on the nonce through `x + ν + ε` alone. -/
def Shift : Prop := ∀ (k : Size) (A : Mat) (x : RealPair) a e w (v : Pair),
  lifted k A (x + (1 - 1 / (P : ℝ))⁻¹ • real (fun i => 2 * k.row.g₁ * v.1 i, fun i => 2 * k.row.g₂ * v.2 i)) a e (w + image A v) =
    (lifted k A x a e w).map (· + v)
def Claim : Prop := SamplerFactor ∧ Smoothing ∧ Split ∧ Shift
end Moulin.Dither
