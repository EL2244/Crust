import Ml87.Common.Hardness
-- A copy of parts of `Common.Ladder.Statement.Convolve` at the constants of ML-DSA-87.
/-! # A stock key plus noise

Adding an independent value to the secret never makes LWE easier, since a reduction adds the image of that value itself. A distribution on
`ℤ` that is log-concave differs from a uniform value on `[-2, 2]` plus an independent value by a factor that reads the class modulo 5 alone.
The lift in `Statement/Lift` reads these definitions. -/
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
/-- The value that is added to `five` to make a Gaussian of width `a` around `u`. -/
def rest (a u : ℝ) : PMF ℤ := quotient 2 (gauss a u)
/-- A pair of Gaussian vectors with widths `a1`, `a2` and a centre for each coefficient. -/
def gaussAt (a1 a2 : ℝ) (u : Vec 7 ℝ × Vec 8 ℝ) : PMF Pair := indep₂ (fun i => gauss a1 (u.1 i)) fun i => gauss a2 (u.2 i)
def restAt (a1 a2 : ℝ) (u : Vec 7 ℝ × Vec 8 ℝ) : PMF Pair := indep₂ (fun i => rest a1 (u.1 i)) fun i => rest a2 (u.2 i)
/-- The chance that `D` accepts a uniform vector. -/
def onUniform (W : World) (D : W.Distinguisher (Vec 8 Fq)) : ℝ := W.Pr do let a ← W.matrix; D a (← sample (unif _))
end Common.Ladder
