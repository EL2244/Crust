import Glaze.Game.Statement.Grid
import JointTest.Statement.Mix

/-! # Glaze at `T < N`: forgery reduces to MLWE with continuous errors and SelfTargetMSIS

The reduction of Lemma E4 of proofs/rime-variants.md. Up to rounding, grid MLWE is the normal form of module-LWE with a uniform secret and real errors, taken here
at two widths. The reduction reads the real samples once and exactly, when it rounds them to the grid. Finite precision is outside the claim.

**The problem.** Both sides carry the errors. It tells `A x + e` from `u + e` modulo `q`, where `u` is a uniform vector of integers. ePrint 2020/119, Section 2.4, states
decisional LWE with these two sides, for errors on the torus. That section has neither modules nor two widths, and it cites hardness from a deviation of 28.5 on, at
this dimension. So the problem is our reading: an assumption of its own at these widths, and not ML-DSA-65's instance. Its normal form is `Common.mlweR`. The fractions
of the samples have one distribution on both sides, so a test on them alone gains nothing (`FractionsBlind`). Given its fraction, the integer part of an error is a
discrete Gaussian around a known centre.

**The link.** `GridLink` is the form with no added term that follows the lemma. It serves tests that rarely accept a uniform vector, as a forger's test does: if `y` bounds
that chance, it adds `2⁻¹⁴ y` to the advantage. `Statement/Decision` has the lemma itself, which adds `2⁻⁹⁹` for each test. `Statement/Integer` has an end at integer errors
of smaller deviations.

**The other published form.** Definition 4.6 of ePrint 2012/090 has uniform reals modulo `q` on the other side. The two advantages differ by at most the statistical
distance between the fractions of the errors and uniform fractions, which is about `2^-56.8` at the deviation 1.4666 (computed). A test on the fractions gains
that much against uniform reals, so a bound in that form would say nothing below this figure. `Statement/UniformReals` proves a gap under `2^-55.7`.
Figures under this gap rest on the form that is stated here. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open JointTest MeasureTheory ProbabilityTheory Function Classical

/-- The public vectors of the first five samples, as rows of a matrix over the ring. Those of the other six samples form a `Mat`. -/
abbrev Square := Fin 5 → Fin 5 → Fin 256 → Fq
/-- The product `A₀ v`. -/
def Square.app (A : Square) (v : Common.Vec 5 Fq) : Common.Vec 5 Fq := fun c => ∑ j, ringMul (A c.divNat j) v j c.modNat
/-- `b + e` modulo `q`, as reals in `[0, q)`. -/
def noisy {n : ℕ} (b : Common.Vec n Fq) (e : Common.Vec n ℝ) : Common.Vec n ℝ := fun i => q * Int.fract (((b i).val + e i) / q)
variable {V : Type} [Inhabited V] (s : ℝ × ℝ) (read : RealPair → PMF V)
/-- The value that `read` gives on `b + e`. The errors `e` have normal coefficients of the deviation `s.1` in the first five samples and `s.2` in the other six. -/
def blurred (b : Common.Vec 5 Fq × Common.Vec 6 Fq) : PMF V :=
  mix ((Common.normal 5 s.1).prod (Common.normal 6 s.2)) fun e => read (noisy b.1 e.1, noisy b.2 e.2)
/-- **MLWE with continuous errors**, of rank 5 with 11 samples. Tell `A x + e` from `u + e` modulo `q`, for uniform vectors `x` and `u` of
integers. The distinguisher reads the reals through `read` and runs `D` on the value. -/
def continuousMlwe (D : Square × Mat → V → P Prop) : ℝ :=
  Pr (do
    let a ← sample (Common.unif (Square × Mat)); let x ← sample (Common.unif (Common.Vec 5 Fq))
    D a (← sample (blurred s read (a.1.app x, a.2.app x)))) -
  Pr (do let a ← sample (Common.unif (Square × Mat)); let u ← sample (Common.unif _); D a (← sample (blurred s read u)))

/-- Rounds each real to the grid `ℤ/64` by a discrete Gaussian of variance `2⁻¹⁰` around it. The result is in units of the grid. -/
def rounding (y : RealPair) : PMF Pair := around (2, 2) ((64 : ℝ) • y)
/-- The deviations that leave room for the rounding. The variances are `σ² - 2⁻¹⁰`. -/
def narrower (σ : ℝ × ℝ) : ℝ × ℝ := (√(σ.1 ^ 2 - 2⁻¹ ^ 10), √(σ.2 ^ 2 - 2⁻¹ ^ 10))
/-- The matrix `A` with `A A₀ = -A₁`. Linear algebra modulo `q` finds it. -/
def cancelling (a : Square × Mat) : Mat := epsilon fun A : Mat => ∀ v, A.app (a.1.app v) = -a.2.app v
/-- **The reduction.** It gives up if `A₀` is singular. Else it runs a distinguisher of grid MLWE on the fractions of the rounded samples
`(b₀, b₁)`, on `A` with a seed of its own, and on `A ⌊b₀⌋ + ⌊b₁⌋`, in which the secret cancels. -/
def normalForm (D : Pair → World.rom.Distinguisher (Common.Vec 6 Fq)) (a : Square × Mat) (b : Pair) : P Prop :=
  if Injective a.1.app then do
    D (fun i => b.1 i % 64, fun i => b.2 i % 64) (← sample (Common.unif Rho), cancelling a)
      (image (cancelling a) (fun i => b.1 i / 64, fun i => b.2 i / 64))
  else pure False
/-- The advantages at this end, for the key-only forger `B`. The solver for SelfTargetMSIS is that of `ToGrid`, and it reads no real number. -/
def hardnessContinuous {ρ : Row} (U : PieceSet ρ) (B : Deal ρ → KeyOnly.Public → P (Bytes × Sig)) : ℝ :=
  let σ : ℝ × ℝ := (ρ.grid.1, ρ.grid.2)
  (1 + 2⁻¹ ^ 16) * ((1 + 2⁻¹ ^ 14) * (|continuousMlwe (narrower σ) rounding
    (normalForm fun r a b => do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2))| +
      World.rom.stmsis65 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) B)))

/-- **The link for search games.** Let `y` bound the chance that a test of grid MLWE accepts a uniform vector. Then the link costs a factor on the sum of the
advantage and `y`. -/
def GridLink : Prop := ∀ (σ : ℝ × ℝ) (D : Pair → World.rom.Distinguisher (Common.Vec 6 Fq)) (y : ℝ), 2⁻¹ ≤ σ.1 → 2⁻¹ ≤ σ.2 →
  Pr (do let a ← sample (Common.unif (Rho × Mat)); let x ← sample (onGrid σ); D x.1 a (← sample (Common.unif _))) ≤ y →
  gridMlwe σ D + y ≤ (1 + 2⁻¹ ^ 14) * (|continuousMlwe (narrower σ) rounding (normalForm D)| + y)
/-- **At `T < N`, forgery reduces to MLWE with continuous errors and SelfTargetMSIS.** -/
def ToContinuous : Prop := Each fun Γ n C U j A => Γ.ρ.T < Γ.ρ.N →
  advantage n C A ≤ n.bound Γ.ρ.m (hardnessContinuous U (forger n C U j A))
/-- **A test that reads the fractions of the samples alone gains nothing.** -/
def FractionsBlind : Prop := ∀ (V : Type) [Inhabited V] s (read : RealPair → PMF V) D,
  continuousMlwe s (fun y => read (fun i => Int.fract (y.1 i), fun i => Int.fract (y.2 i))) D = 0
/-- **The parts are well defined.** The mixture meets the premises of `Mixes`, and a block that is not singular has one matrix `A`. -/
def Defined : Prop := (∀ b, Measurable (rounding · b)) ∧ (∀ n (b : Common.Vec n Fq), Measurable (noisy b)) ∧
  ∀ a : Square × Mat, Injective a.1.app → ∃! A : Mat, ∀ v, A.app (a.1.app v) = -a.2.app v

end Glaze.Game
