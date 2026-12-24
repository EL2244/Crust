import Common.Ladder.Statement.Hint
import Common.Ladder.Statement.Counts
/-! # The Rényi factor for Gaussians with the classes averaged, and the widths at which the bounds have content

The closed Rényi exponent of `WideGaussian`, `GaussianKey` and `HintDirect` takes each class modulo 9 at its largest error, and is
about twice the true one at large orders. Here the classes are averaged. The error of a class is near `2 r cos θ` at nine evenly spaced angles,
whose square has the mean `2 r²`. -/
noncomputable section
namespace Common.Ladder
open Finset
open scoped ENNReal

/-- The Rényi sum of order `α` of a Gaussian's classes modulo 9 against uniform. -/
def classSum (α a u : ℝ) : ℝ≥0∞ := (∑ r : Fin 9, (9 * classMass 9 (gauss a u) r.val) ^ α) / 9
/-- The size `r` of the first harmonic of the classes. -/
def ripple (a : ℝ) : ℝ := Real.exp (-2 * Real.pi ^ 2 * a ^ 2 / 81)
/-- **Hint-MLWE at the exact class sums.** The Rényi clause of `HintDirect`, with any bounds `k₁`, `k₂` on the sums at all
centres. -/
def HintClasses : Prop := ∀ (W : World) (H : Hinting) (x α k₁ k₂ : ℝ) (D : W.Distinguisher (Vec 6 Fq × (Fin H.N → Hint))),
  H.Fit → 0 ≤ x → 49 * x < 1 → 1 < α → 1 ≤ k₁ → 1 ≤ k₂ →
  (∀ u, classSum α H.a₁ u ≤ .ofReal k₁) → (∀ u, classSum α H.a₂ u ≤ .ofReal k₂) →
  H.real D ≤ 128 * Real.exp (-x * H.B) / (1 - 49 * x) ^ H.N + H.N / 2 ^ 256 +
    Real.exp (1 / 2 ^ 240) * (k₁ ^ 1280 * k₂ ^ 1536) ^ (1 / α) * (W.mlwe65 (H.toStock D) + H.ideal D) ^ (1 - 1 / α)
/-- **Hint-MLWE at the largest class masses.** The plain factor of `HintDirect`, with any bounds `k₁`, `k₂` on nine times the
mass of a class at all centres. From width 2 on `1 + slack` is such a bound. -/
def HintMasses : Prop := (∀ (W : World) (H : Hinting) (x k₁ k₂ : ℝ) (D : W.Distinguisher (Vec 6 Fq × (Fin H.N → Hint))),
    H.Fit → 0 ≤ x → 49 * x < 1 → 1 ≤ k₁ → 1 ≤ k₂ → (∀ u y, 9 * classMass 9 (gauss H.a₁ u) y ≤ .ofReal k₁) →
    (∀ u y, 9 * classMass 9 (gauss H.a₂ u) y ≤ .ofReal k₂) →
    H.real D ≤ 128 * Real.exp (-x * H.B) / (1 - 49 * x) ^ H.N + H.N / 2 ^ 256 +
      Real.exp (1 / 2 ^ 240) * (k₁ ^ 1280 * k₂ ^ 1536) * (W.mlwe65 (H.toStock D) + H.ideal D)) ∧
  ∀ a u : ℝ, 2 ≤ a → ∀ y, 9 * classMass 9 (gauss a u) y ≤ .ofReal (1 + slack a)
/-- **Bits lost by that factor** over all 2,816 coefficients, as (width, bits). -/
def MassSizes : Prop := ∀ w ∈ ([(4, 162), (5, 19), (5.5, 5.2), (6, 1.3), (7, 0.06)] : List (ℝ × ℝ)),
  (1 + slack w.1) ^ 1280 * (1 + slack w.1) ^ 1536 ≤ 2 ^ w.2
/-- **The class sums in closed form,** at each centre, for orders up to `1/(2r)`. -/
def SharpSum : Prop := ∀ a u α : ℝ, 2 ≤ a → 0 < α → 2 * α * ripple a ≤ 1 →
  classSum α a u ≤ .ofReal (Real.exp (α * (α * ripple a ^ 2 + 4 * ripple a ^ 4)))
/-- The Rényi factor that this gives over all 2,816 coefficients. -/
def sharp (α a₁ a₂ : ℝ) : ℝ :=
  Real.exp (1280 * (α * ripple a₁ ^ 2 + 4 * ripple a₁ ^ 4) + 1536 * (α * ripple a₂ ^ 2 + 4 * ripple a₂ ^ 4))
/-- **The Rényi clauses with this factor:** for MLWE with a Gaussian secret, for key-only forgery under a Gaussian key, and
for Hint-MLWE. The reductions are those of `WideGaussian`, `GaussianKey` and `HintDirect`. -/
def SharpRenyi : Prop := ∀ (W : World) (α : ℝ), 1 < α →
  (∀ (a₁ a₂ : ℝ) u, 2 ≤ a₁ → 2 ≤ a₂ → 2 * α * ripple a₁ ≤ 1 → 2 * α * ripple a₂ ≤ 1 →
    (∀ D, onReal W (gaussAt a₁ a₂ u) D ≤
      sharp α a₁ a₂ * (W.mlwe65 (widenM (restAt a₁ a₂ u) D) + onUniform W D) ^ (1 - 1 / α)) ∧
    ∀ full ω (B : KeyOnly W), W.Consistent → W.nma full (gaussAt a₁ a₂ u) ω B ≤ sharp α a₁ a₂ *
      (W.mlwe65 (widenM (restAt a₁ a₂ u) (toMlwe W full ω B)) + W.stmsis65 (toStmsis W full B)) ^ (1 - 1 / α)) ∧
  ∀ (H : Hinting) (x : ℝ) D, H.Fit → 0 ≤ x → 49 * x < 1 → 2 * α * ripple H.a₁ ≤ 1 → 2 * α * ripple H.a₂ ≤ 1 →
    H.real D ≤ 128 * Real.exp (-x * H.B) / (1 - 49 * x) ^ H.N + H.N / 2 ^ 256 +
      Real.exp (1 / 2 ^ 240) * sharp α H.a₁ H.a₂ * (W.mlwe65 (H.toStock D) + H.ideal D) ^ (1 - 1 / α)
/-- **Bits lost** at an advantage of `2^-192`, as (width of both parts, order, bits). Each order is admitted by `SharpRenyi`. -/
def SharpSizes : Prop := ∀ w ∈ ([(3.5, 4, 90), (4, 11, 36), (5, 96, 4), (5.5, 346, 1.2), (6, 1404, 0.28), (7, 33355, 0.02)] :
    List (ℝ × ℝ × ℝ)),
  2 * w.2.1 * ripple w.1 ≤ 1 ∧ sharp w.2.1 w.1 w.1 * (1 / 2 ^ 192) ^ (1 - 1 / w.2.1) ≤ 2 ^ (w.2.2 - 192)
/-- The closed Rényi factor of `WideGaussian`, `GaussianKey`, `RoundedSecret` and `HintDirect`. -/
def blunt (α a₁ a₂ : ℝ) : ℝ := Real.exp (α * (640 * slack a₁ ^ 2 + 768 * slack a₂ ^ 2))
/-- **Where the bounds are void,** at an advantage of `2^-192`. With both widths up to 5.7 the distance is at least 1, up to
3.9 so is the bound by the factor, up to 3.24 that by the closed Rényi factor at each order, and up to 3 that by `sharp`.
The first three have content at 5.75, 4 and 3.3. At width 4 the closed Rényi factor loses 50 bits or more. -/
def LowWidths : Prop := let e : ℝ := 1 / 2 ^ 192
  (∀ a₁ a₂ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ →
    (a₁ ≤ 5.7 → a₂ ≤ 5.7 → 1 ≤ 640 * slack a₁ + 768 * slack a₂) ∧
    (a₁ ≤ 3.9 → a₂ ≤ 3.9 → 1 ≤ Real.exp (1280 * slack a₁ + 1536 * slack a₂) * e) ∧
    (a₁ ≤ 3.24 → a₂ ≤ 3.24 → ∀ α, 1 < α → 1 ≤ blunt α a₁ a₂ * e ^ (1 - 1 / α)) ∧
    (a₁ ≤ 3 → a₂ ≤ 3 → ∀ α, 1 < α → 1 ≤ sharp α a₁ a₂ * e ^ (1 - 1 / α))) ∧
  640 * slack 5.75 + 768 * slack 5.75 ≤ 0.9 ∧ Real.exp (1280 * slack 4 + 1536 * slack 4) * e ≤ 1 / 2 ^ 27 ∧
  blunt 2.2 3.3 3.3 * e ^ (1 - 1 / 2.2 : ℝ) ≤ 1 / 2 ^ 15 ∧ ∀ α, 1 < α → 1 / 2 ^ 142 ≤ blunt α 4 4 * e ^ (1 - 1 / α)
end Common.Ladder
