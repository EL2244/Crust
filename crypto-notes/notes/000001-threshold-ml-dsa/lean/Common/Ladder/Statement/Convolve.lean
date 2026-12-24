import Common.Hardness
/-! # Climbing to ML-DSA-65's own MLWE

Adding an independent value to the secret never makes LWE easier: a reduction adds the image of that value itself. So
MLWE at any distribution of the form (uniform on `[-4, 4]`) + (any independent value) is at least as hard as the instance in
ML-DSA-65's proof. Uniform distributions on `9 m` consecutive values have this form exactly, and wide discrete Gaussians nearly. Reductions draw the
added value exactly, so the precision of a sampler is a further term, which `Swap` prices. -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q A S T : Type} {R : Q → Type}

/-- The distinguisher that adds the image of a fresh draw from `ν` to its challenge and runs `D`. -/
def widen [Add T] (f : A → S → T) (ν : PMF S) (D : A → T → Prog Q R Prop) (a : A) (t : T) : Prog Q R Prop := do
  D a (t + f a (← sample ν))
/-- The same for MLWE. -/
abbrev widenM {W : World} (ν : PMF Pair) (D : W.Distinguisher (Vec 6 Fq)) : W.Distinguisher (Vec 6 Fq) :=
  widen (fun a => image a.2) ν D
/-- **Convolution.** The advantage at the distribution `χ * ν` equals that of `widen` at `χ`, for any additive map. -/
def Convolution : Prop :=
  (∀ (Q A S T : Type) (R : Q → Type) [Add S] [AddGroup T] [Fintype T] (E : Env Q R) (pub : Prog Q R A) (f : A → S → T)
    (χ ν : PMF S) D, (∀ a s s', f a (s + s') = f a s + f a s') → lwe E pub f (conv χ ν) D = lwe E pub f χ (widen f ν D)) ∧
  ∀ (W : World) (χ ν : PMF Pair) D, W.mlwe (conv χ ν) D = W.mlwe χ (widenM ν D)
/-- The uniform distribution on `[-4, 4]`. -/
abbrev nine : PMF ℤ := interval (-4) 8
/-- If each coefficient is `nine` plus an independent value, the problem is no easier than ML-DSA-65's own. Uniform distributions on
`9 m` consecutive values are a case. -/
def Coefficients : Prop :=
  (∀ ν1 ν2, indep₂ (fun i => conv nine (ν1 i)) (fun i => conv nine (ν2 i)) = conv Stock.key (indep₂ ν1 ν2)) ∧
  (∀ (W : World) ν1 ν2 D, W.mlwe (indep₂ (fun i => conv nine (ν1 i)) fun i => conv nine (ν2 i)) D =
    W.mlwe65 (widenM (indep₂ ν1 ν2) D)) ∧
  (∀ (lo : ℤ) (m : ℕ), interval lo (9 * m + 8) = conv nine ((fun x => 9 * x + lo + 4) <$> interval 0 m)) ∧
  ∀ n lo w, boxInt n lo w = each _ fun _ => interval lo w
/-- `N` secrets under one matrix: sample `τ` is the challenge, earlier samples are real and later ones uniform. -/
def atSample {W : World} {N : ℕ} (χ : PMF Pair) (D : W.Distinguisher (Fin N → Vec 6 Fq)) (τ : Fin N) :
    W.Distinguisher (Vec 6 Fq) := fun a t => do
  D a (← sample (each N fun i => if i < τ then image a.2 <$> χ else if i = τ then pure t else unif _))
/-- `N` samples with independent secrets cost a sum of `N` terms. -/
def Samples : Prop := ∀ (W : World) (N : ℕ) (χ : PMF Pair) (D : W.Distinguisher (Fin N → Vec 6 Fq)),
  lwe W.env W.matrix (fun a s i => image a.2 (s i)) (each N fun _ => χ) D = ∑ τ, W.mlwe χ (atSample χ D τ)

/-! ## Other shapes of the matrix -/
/-- A matrix with `k` rows and `l` columns over `R_q`. -/
abbrev MatOf (k l : ℕ) := Fin k → Fin l → Fin 256 → Fq
/-- `A s₁ + s₂` for such a matrix. -/
def imageOf {k l : ℕ} (A : MatOf k l) (s : Vec l ℤ × Vec k ℤ) : Vec k Fq :=
  fun c => ∑ j, ringMul (A c.divNat j) (modq s.1) j c.modNat + modq s.2 c
/-- MLWE on a uniform `k` by `l` matrix, with independent coefficients drawn from `p`. -/
def mlweOf (E : Env Q R) (k l : ℕ) (p : PMF ℤ) (D : MatOf k l → Vec k Fq → Prog Q R Prop) : ℝ :=
  lwe E (sample (unif _)) imageOf (do pure (← each _ fun _ => p, ← each _ fun _ => p)) D
/-- Drops the last row, with its part of the sample. -/
def dropRow {k l : ℕ} (D : MatOf k l → Vec k Fq → Prog Q R Prop) (A : MatOf (k + 1) l) (t : Vec (k + 1) Fq) : Prog Q R Prop :=
  D (fun i => A i.castSucc) fun c => t (finProdFinEquiv (c.divNat.castSucc, c.modNat))
/-- Adds a uniform last column, with a fresh secret for it. -/
def addColumn {k l : ℕ} (p : PMF ℤ) (D : MatOf k (l + 1) → Vec k Fq → Prog Q R Prop) (A : MatOf k l) (t : Vec k Fq) :
    Prog Q R Prop := do
  let b ← sample (unif (MatOf k 1)); let s ← sample (each (1 * 256) fun _ => p)
  D (fun i => Fin.snoc (A i) (b i 0)) (t + imageOf b (s, 0))
/-- Fewer rows and more columns make MLWE no easier, and the shape 6 by 5 at `nine` is ML-DSA-65's instance. -/
def Shapes : Prop := (∀ (Q : Type) (R : Q → Type) (E : Env Q R) (k l : ℕ) (p : PMF ℤ),
    (∀ D, mlweOf E k l p D = mlweOf E (k + 1) l p (dropRow D)) ∧
    ∀ D, mlweOf E k (l + 1) p D = mlweOf E k l p (addColumn p D)) ∧
  ∀ D : Mat → Vec 6 Fq → P Prop, mlweOf World.rom.env 6 5 nine D = World.rom.mlwe65 fun a => D a.2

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
/-- No such sum is nearer to `p` in the Rényi divergence of any real order above 1, and each is uniform modulo `m`. -/
def Nearest : Prop := ∀ (η : ℕ) (p ν : PMF ℤ), let m := 2 * η + 1; let p' := conv (interval (-η) (2 * η)) ν
  (∀ x, classMass m p' x = 1 / m) ∧ ∀ α : ℝ, 1 < α → (∑ r : Fin m, (m * classMass m p r.val) ^ α) / m ≤ renyi α p p'
/-- A bound on the error of a discrete Gaussian of width `a` from uniform modulo 9. -/
def slack (a : ℝ) : ℝ := let r := Real.exp (-2 * Real.pi ^ 2 * a ^ 2 / 81); 2 * r + 4 * r ^ 4
/-- The value that is added to `nine` to make a Gaussian of width `a` around `u`. -/
def rest (a u : ℝ) : PMF ℤ := quotient 4 (gauss a u)
/-- **Gaussians.** From width 2 on, a discrete Gaussian at any centre is near `nine` plus `rest`: within a ratio of
`1 + slack` one way and `1/(1 - slack)` the other, within half the slack in distance, and within `exp(α² slack²/2)` at
Rényi order `α`. -/
def Gaussians : Prop := ∀ a u : ℝ, 2 ≤ a → let p := gauss a u; let p' := conv nine (rest a u)
  RatioLe (.ofReal (1 + slack a)) p p' ∧ RatioLe (.ofReal (1 - slack a)⁻¹) p' p ∧ statDist p p' ≤ slack a / 2 ∧
  (∀ α : ℝ, 1 < α → renyi α p p' ≤ .ofReal (Real.exp (α ^ 2 * slack a ^ 2 / 2))) ∧
  slack a < 1 ∧ ∀ x, |9 * (classMass 9 p x).toReal - 1| ≤ slack a
/-- A pair of Gaussian vectors with widths `a1`, `a2` and a centre for each coefficient. -/
def gaussAt (a1 a2 : ℝ) (u : Vec 5 ℝ × Vec 6 ℝ) : PMF Pair := indep₂ (fun i => gauss a1 (u.1 i)) fun i => gauss a2 (u.2 i)
def restAt (a1 a2 : ℝ) (u : Vec 5 ℝ × Vec 6 ℝ) : PMF Pair := indep₂ (fun i => rest a1 (u.1 i)) fun i => rest a2 (u.2 i)
/-- The probability that `D` accepts a real sample at `χ`, and a uniform one. -/
def onReal (W : World) (χ : PMF Pair) (D : W.Distinguisher (Vec 6 Fq)) : ℝ :=
  W.Pr do let a ← W.matrix; D a (image a.2 (← sample χ))
def onUniform (W : World) (D : W.Distinguisher (Vec 6 Fq)) : ℝ := W.Pr do let a ← W.matrix; D a (← sample (unif _))
/-- **Wide Gaussian MLWE is ML-DSA-65's MLWE,** up to a distance, a factor, or a Rényi factor. The distance is under `2^-128`
from width 20 on. The factor is under 2 from width 6.2 on and serves proofs against forgery. The Rényi exponent is about
twice the true one, which `AnyWidth` gives exactly and `SharpRenyi` nearly. At an advantage of `2^-192` all three are void up to width 3.24 (`LowWidths`). -/
def WideGaussian : Prop := ∀ (W : World) (a1 a2 : ℝ) u D, 2 ≤ a1 → 2 ≤ a2 →
  let e := W.mlwe65 (widenM (restAt a1 a2 u) D)
  |W.mlwe (gaussAt a1 a2 u) D - e| ≤ 640 * slack a1 + 768 * slack a2 ∧
  onReal W (gaussAt a1 a2 u) D ≤ Real.exp (1280 * slack a1 + 1536 * slack a2) * (e + onUniform W D) ∧
  ∀ α : ℝ, 1 < α → onReal W (gaussAt a1 a2 u) D ≤
    Real.exp (α * (640 * slack a1 ^ 2 + 768 * slack a2 ^ 2)) * (e + onUniform W D) ^ (1 - 1 / α)
/-- `p` is log-concave and meets each class modulo 9. -/
def Splits (p : PMF ℤ) : Prop := LogConcave p ∧ ∀ x, classMass 9 p x ≠ 0
/-- **Any log-concave secret.** The factor is the product over coefficients of the largest `9 · classMass`, or of the
Rényi sums of the classes against uniform. -/
def AnyWidth : Prop := ∀ (W : World) p1 p2 D (k1 : Fin (5 * 256) → ℝ) (k2 : Fin (6 * 256) → ℝ),
  (∀ i, Splits (p1 i) ∧ 0 ≤ k1 i) → (∀ i, Splits (p2 i) ∧ 0 ≤ k2 i) →
  let e := W.mlwe65 (widenM (indep₂ (fun i => quotient 4 (p1 i)) fun i => quotient 4 (p2 i)) D) + onUniform W D
  ((∀ i x, 9 * classMass 9 (p1 i) x ≤ .ofReal (k1 i)) → (∀ i x, 9 * classMass 9 (p2 i) x ≤ .ofReal (k2 i)) →
    onReal W (indep₂ p1 p2) D ≤ (∏ i, k1 i) * (∏ i, k2 i) * e) ∧
  ∀ α : ℝ, 1 < α → (∀ i, (∑ r : Fin 9, (9 * classMass 9 (p1 i) r.val) ^ α) / 9 ≤ .ofReal (k1 i)) →
    (∀ i, (∑ r : Fin 9, (9 * classMass 9 (p2 i) r.val) ^ α) / 9 ≤ .ofReal (k2 i)) →
    onReal W (indep₂ p1 p2) D ≤ ((∏ i, k1 i) * ∏ i, k2 i) ^ (1 / α) * e ^ (1 - 1 / α)
/-- Sizes of the slack. At width 21 the distance over all 2,816 coefficients is under `2^-143`. The factor is under 2 at
width 6 over 1,536 coefficients, and at width 13 over `2^40` keys. At width 10 so is the Rényi factor of order 256. -/
def Sizes : Prop := slack 10 ≤ 1 / 2 ^ 34 ∧ slack 13 ≤ 1 / 2 ^ 58 ∧ slack 17 ≤ 1 / 2 ^ 100 ∧ slack 21 ≤ 1 / 2 ^ 154 ∧
  1408 * slack 21 ≤ 1 / 2 ^ 143 ∧ Real.exp (1536 * slack 6) ≤ 2 ∧ Real.exp (2816 * slack 13) ^ 2 ^ 40 ≤ 2 ∧
  Real.exp (256 * (1408 * slack 10 ^ 2)) ^ 2 ^ 40 ≤ 2
/-- A coin that is true with probability `x`, for `x ≤ 1`. -/
def coin (x : ℝ≥0∞) : PMF Prop :=
  let w : Prop → ℝ≥0∞ := fun b => if b then x else 1 - x
  if h : ∑ b, w b = 1 then .ofFintype w h else pure False
/-- The distinguisher for one fixed fraction `f`: it widens its challenge to a Gaussian around `-f` and accepts with the
probability that `D` gives. -/
def atFraction (a1 a2 : ℝ) (D : Mat → Vec 5 ℝ × Vec 6 ℝ → Vec 6 Fq → ℝ≥0∞) (f : Vec 5 ℝ × Vec 6 ℝ) :
    World.rom.Distinguisher (Vec 6 Fq) :=
  widenM (restAt a1 a2 (-f)) fun a t => sample (coin (D a.2 f t))
/-- The probability that `D` accepts in one run of `mlweR`, where `b A e'` gives the sample. -/
def runR (a1 a2 : ℝ) (D : Mat → Vec 5 ℝ × Vec 6 ℝ → Vec 6 Fq → ℝ≥0∞) (b : Mat → Pair → PMF (Vec 6 Fq)) : ℝ :=
  (∫⁻ e, mean (unif Mat) (fun A => mean (b A (fun i => round (e.1 i), fun i => round (e.2 i)))
    (D A (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i)))) ∂(normal 5 a1).prod (normal 6 a2)).toReal
/-- The real run and the uniform run. -/
def realR (a1 a2 : ℝ) (D : Mat → Vec 5 ℝ × Vec 6 ℝ → Vec 6 Fq → ℝ≥0∞) : ℝ := runR a1 a2 D fun A e => pure (image A e)
def uniformR (a1 a2 : ℝ) (D : Mat → Vec 5 ℝ × Vec 6 ℝ → Vec 6 Fq → ℝ≥0∞) : ℝ := runR a1 a2 D fun _ _ => unif _
/-- **MLWE with a rounded secret** of widths from 2 on is ML-DSA-65's MLWE at the best fraction, up to a distance, a
factor, or a Rényi factor, all void up to width 3.24 at `2^-192` (`LowWidths`). Since `D` is a function and no program, so is the reduction, and the fraction is advice to it.
The claim serves proofs that end in `mlweR`. `HintDirect` goes from Hint-MLWE to ML-DSA-65's MLWE by a program. -/
def RoundedSecret : Prop := ∀ (a1 a2 : ℝ) (D : Mat → Vec 5 ℝ × Vec 6 ℝ → Vec 6 Fq → ℝ≥0∞) (ε : ℝ), 2 ≤ a1 → 2 ≤ a2 →
  (∀ A f t, D A f t ≤ 1) → (∀ A t, Measurable fun f => D A f t) →
  (∀ f, |World.rom.mlwe65 (atFraction a1 a2 D f)| ≤ ε) →
  mlweR a1 a2 D = |realR a1 a2 D - uniformR a1 a2 D| ∧ mlweR a1 a2 D ≤ ε + 640 * slack a1 + 768 * slack a2 ∧
  realR a1 a2 D ≤ Real.exp (1280 * slack a1 + 1536 * slack a2) * (ε + uniformR a1 a2 D) ∧
  ∀ α : ℝ, 1 < α → realR a1 a2 D ≤
    Real.exp (α * (640 * slack a1 ^ 2 + 768 * slack a2 ^ 2)) * (ε + uniformR a1 a2 D) ^ (1 - 1 / α)
end Common.Ladder
