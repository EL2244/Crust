import Ml87.Common.Hardness
-- A copy of `Common.Ladder.Statement.Convolve` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Climbing to ML-DSA-87's own MLWE

Adding an independent value to the secret never makes LWE easier: a reduction adds the image of that value itself. So
MLWE at any distribution of the form (uniform on `[-2, 2]`) + (anything) is at least as hard as the instance in
ML-DSA-87's proof. Uniform distributions on `5 m` values have this form exactly, and wide discrete Gaussians nearly. Reductions draw the
added value exactly, so the precision of a sampler is a further term. -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q A S T : Type} {R : Q → Type}

/-- The distinguisher that adds the image of a fresh draw from `ν` to its challenge and runs `D`. -/
def widen [Add T] (f : A → S → T) (ν : PMF S) (D : A → T → Prog Q R Prop) (a : A) (t : T) : Prog Q R Prop := do
  D a (t + f a (← sample ν))
/-- The same for MLWE. -/
abbrev widenM {W : World} (ν : PMF Pair) (D : W.Distinguisher (Vec 8 Fq)) : W.Distinguisher (Vec 8 Fq) :=
  widen (fun a => image a.2) ν D
/-- The uniform distribution on `[-2, 2]`. -/
abbrev five : PMF ℤ := interval (-2) 4
/-- If each coefficient is `five` plus an independent value, the problem is ML-DSA-87's own. Uniform distributions on
`5 m` consecutive values are a case. -/
def Coefficients : Prop :=
  (∀ ν1 ν2, indep₂ (fun i => conv five (ν1 i)) (fun i => conv five (ν2 i)) = conv Stock.key (indep₂ ν1 ν2)) ∧
  (∀ (W : World) ν1 ν2 D, W.mlwe (indep₂ (fun i => conv five (ν1 i)) fun i => conv five (ν2 i)) D =
    W.mlwe87 (widenM (indep₂ ν1 ν2) D)) ∧
  (∀ (lo : ℤ) (m : ℕ), interval lo (5 * m + 4) = conv five ((fun x => 5 * x + lo + 2) <$> interval 0 m)) ∧
  ∀ n lo w, boxInt n lo w = each _ fun _ => interval lo w
/-! ## Taking a uniform value out of a distribution -/
/-- The mass of the class of `x` modulo `m`. -/
def classMass (m : ℕ) (p : PMF ℤ) (x : ℤ) : ℝ≥0∞ := ∑' k : ℤ, p (x + m * k)
/-- The probability that a draw from `p` is at most `x`, given that it lies in the class of `x` modulo `m`. -/
def below (m : ℕ) (p : PMF ℤ) (x : ℤ) : ℝ := ((∑' k : ℕ, p (x - m * k)) / classMass m p x).toReal
/-- The distribution whose distribution function is `y ↦ below (2 η + 1) p (y - η)`, if that function rises. It is drawn
by inverting this function. -/
def quotient (η : ℕ) (p : PMF ℤ) : PMF ℤ :=
  let w := fun y : ℤ => ENNReal.ofReal (below (2 * η + 1) p (y - η) - below (2 * η + 1) p (y - η - 1))
  if h : HasSum w 1 then ⟨w, h⟩ else pure 0
/-- The ratio `p (x + 1) / p x` falls as `x` grows. -/
def LogConcave (p : PMF ℤ) : Prop := ∀ x y, x ≤ y → p x * p (y + 1) ≤ p (x + 1) * p y
/-- The masses rise up to `a` and fall from `a` on. -/
def Unimodal (p : PMF ℤ) (a : ℤ) : Prop := (∀ x, x < a → p x ≤ p (x + 1)) ∧ ∀ x, a ≤ x → p (x + 1) ≤ p x
/-- **Deconvolution.** A uniform value on `m = 2 η + 1` consecutive integers plus an independent value is uniform modulo
`m`. For a log-concave `p` this is the only obstacle: `p` differs from such a sum `p'` by a factor that depends on the class
alone. The same holds for a unimodal `p` that is uniform modulo `m`, where `p = p'`. Discrete Gaussians are log-concave. -/
def Deconvolution : Prop := (∀ (η : ℕ) (p : PMF ℤ), let m := 2 * η + 1
    let p' := conv (interval (-η) (2 * η)) (quotient η p)
    (∀ x, classMass m p x ≠ 0) → (LogConcave p ∨ ∃ a, Unimodal p a ∧ ∀ x, classMass m p x = 1 / m) →
    (∀ x, p x = m * classMass m p x * p' x) ∧ ((∀ x, classMass m p x = 1 / m) → p = p') ∧ RatioLe m (quotient η p) p' ∧
    ∀ α : ℝ, 1 < α → renyi α p p' = (∑ r : Fin m, (m * classMass m p r.val) ^ α) / m) ∧
  ∀ a u : ℝ, a ≠ 0 → LogConcave (gauss a u) ∧ ∀ m x, classMass m (gauss a u) x ≠ 0
/-- A bound on the error of a discrete Gaussian of width `a` from uniform modulo 5. -/
def slack (a : ℝ) : ℝ := let r := Real.exp (-2 * Real.pi ^ 2 * a ^ 2 / 25); 2 * r + 4 * r ^ 4
/-- The value that is added to `five` to make a Gaussian of width `a` around `u`. -/
def rest (a u : ℝ) : PMF ℤ := quotient 2 (gauss a u)
/-- **Gaussians.** From width 2 on, a discrete Gaussian at any centre is near `five` plus `rest`: within a ratio of
`1 + slack` one way and `1/(1 - slack)` the other, within half the slack in distance, and within `exp(α² slack²/2)` at
Rényi order `α`. -/
def Gaussians : Prop := ∀ a u : ℝ, 2 ≤ a → let p := gauss a u; let p' := conv five (rest a u)
  RatioLe (.ofReal (1 + slack a)) p p' ∧ RatioLe (.ofReal (1 - slack a)⁻¹) p' p ∧ statDist p p' ≤ slack a / 2 ∧
  (∀ α : ℝ, 1 < α → renyi α p p' ≤ .ofReal (Real.exp (α ^ 2 * slack a ^ 2 / 2))) ∧
  slack a < 1 ∧ ∀ x, |5 * (classMass 5 p x).toReal - 1| ≤ slack a
/-- A pair of Gaussian vectors with widths `a1`, `a2` and a centre for each coefficient. -/
def gaussAt (a1 a2 : ℝ) (u : Vec 7 ℝ × Vec 8 ℝ) : PMF Pair := indep₂ (fun i => gauss a1 (u.1 i)) fun i => gauss a2 (u.2 i)
def restAt (a1 a2 : ℝ) (u : Vec 7 ℝ × Vec 8 ℝ) : PMF Pair := indep₂ (fun i => rest a1 (u.1 i)) fun i => rest a2 (u.2 i)
end Common.Ladder
