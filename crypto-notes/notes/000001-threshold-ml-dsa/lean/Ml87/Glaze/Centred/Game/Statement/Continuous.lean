import Ml87.Glaze.Centred.Game.Statement.Grid
import Ml87.Glaze.JointTest.Statement.Mix
-- A copy of `Glaze.Centred.Game.Statement.Continuous` at the constants of ML-DSA-87.
/-! # Glaze at `T < N`: forgery reduces to MLWE with continuous errors and SelfTargetMSIS

The reduction of Lemma E4 of proofs/rime-variants.md. Up to rounding, grid MLWE is the normal form of module-LWE with a uniform secret and real errors, taken here at two
widths: 0.999 in seven samples, and 0.661 in eight (0.999 on the wider key). The reduction reads the real samples once and exactly, when it rounds them
to the grid. Finite precision is outside the claim. `Centred/Statement/Linked` joins it to the bounds for dealt and for shifted keys.

**The problem.** Both sides carry the errors. It tells `A x + e` from `u + e` modulo `q`, where `u` is a uniform vector of integers. ePrint 2020/119, Section 2.4, states
decisional LWE with these two sides, for errors on the torus. That section has neither modules nor two widths, and it cites hardness from a deviation of 33.8 on, at this
dimension, which is 34 and 51 times the widths here (computed). So the problem is our reading, and we know no published definition of that form. The fractions of the
samples have one distribution on both sides, so a test on them alone gains nothing (`FractionsBlind`). Given its fraction, the integer part of an error is a discrete Gaussian
around a known centre.

**The link.** `GridLink` is the form that follows the proof of Lemma E4 in proofs/rime-variants.md. It serves tests that rarely accept a uniform vector, as a
forger's test does: if `y` bounds that
chance, it adds `2⁻¹⁴ y` to the advantage. So it says nothing of advantages under `2⁻¹⁵` for a test that accepts half of the uniform vectors. Its factor stands under the
price of the step to the grid (`LinkCost`).

**It adds no security.** A test of this problem sees more than a test of grid MLWE (exact reals and narrower errors), and its hardness implies that of grid MLWE up to the costs of the link.
For the written reduction the advantage on the grid is at most that at this end, up to these costs (`GridLink`). So a bound at this end is its twin on the grid under an
assumption that is at least as strong. It changes the form of the assumption and gives no second footing.

**It stays an assumption of its own.** The deviations lie below the 1.41 of a key of ML-DSA-87, so the instance is not the standard's and category 5 is not reached. No claim links
it to MLWE with integer errors. The factor of Lemma E5 passes `2¹⁶⁰` on the wider key and `2¹⁴⁰⁰` on the other for each split of the variance that the lemma admits (computed by code/calc/variants/glaze_87_lean_figures.py).
After that lemma, proofs/rime-variants.md sketches a cheaper end by a Rényi step, which loses over 130 bits at the deviation 0.66 and has no figure at 0.999, and no claim holds it.

**The other published form.** Definition 4.6 of ePrint 2012/090 has uniform reals modulo `q` on the other side. The two advantages differ by at most the statistical
distance between the fractions of the errors and uniform fractions, which is about `2^-7.8`, and `2^-23.3` on the wider key (computed by the same script). A test on the fractions gains
that much against uniform reals, so a bound in that form would say nothing below these figures. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open JointTest MeasureTheory ProbabilityTheory Function Classical

/-- The public vectors of the first seven samples, as rows of a matrix over the ring. Those of the other eight samples form a `Mat`. -/
abbrev Square := Fin 7 → Fin 7 → Fin 256 → Fq
/-- The product `A₀ v`. -/
def Square.app (A : Square) (v : Common.Vec 7 Fq) : Common.Vec 7 Fq := fun c => ∑ j, ringMul (A c.divNat j) v j c.modNat
/-- `b + e` modulo `q`, as reals in `[0, q)`. -/
def noisy {n : ℕ} (b : Common.Vec n Fq) (e : Common.Vec n ℝ) : Common.Vec n ℝ := fun i => q * Int.fract (((b i).val + e i) / q)
variable {V : Type} [Inhabited V] (s : ℝ × ℝ) (read : RealPair → PMF V)
/-- The value that `read` gives on `b + e`. The errors `e` have normal coefficients of the deviation `s.1` in the first seven samples and `s.2` in the other eight. -/
def blurred (b : Common.Vec 7 Fq × Common.Vec 8 Fq) : PMF V :=
  mix ((Common.normal 7 s.1).prod (Common.normal 8 s.2)) fun e => read (noisy b.1 e.1, noisy b.2 e.2)
/-- **MLWE with continuous errors**, of rank 7 with 15 samples. Tell `A x + e` from `u + e` modulo `q`, for uniform vectors `x` and `u` of
integers. The distinguisher reads the reals through `read` and runs `D` on the value. -/
def continuousMlwe (D : Square × Mat → V → P Prop) : ℝ :=
  Pr (do
    let a ← sample (Common.unif (Square × Mat)); let x ← sample (Common.unif (Common.Vec 7 Fq))
    D a (← sample (blurred s read (a.1.app x, a.2.app x)))) -
  Pr (do let a ← sample (Common.unif (Square × Mat)); let u ← sample (Common.unif _); D a (← sample (blurred s read u)))

/-- Rounds each real to the grid `ℤ/64` by a discrete Gaussian of variance `2⁻¹⁰` around it. The result is in units of the grid. -/
def rounding (y : RealPair) : PMF Pair := around (2, 2) 2 ((64 : ℝ) • y)
/-- The deviations that leave room for the rounding. The variances are `σ² - 2⁻¹⁰`. -/
def narrower (σ : ℝ × ℝ) : ℝ × ℝ := (√(σ.1 ^ 2 - 2⁻¹ ^ 10), √(σ.2 ^ 2 - 2⁻¹ ^ 10))
/-- The matrix `A` with `A A₀ = -A₁`. Linear algebra modulo `q` finds it. -/
def cancelling (a : Square × Mat) : Mat := epsilon fun A : Mat => ∀ v, A.app (a.1.app v) = -a.2.app v
/-- **The reduction.** It gives up if `A₀` is singular. Else it runs a distinguisher of grid MLWE on the fractions of the rounded samples
`(b₀, b₁)`, on `A` with a seed of its own, and on `A ⌊b₀⌋ + ⌊b₁⌋`, in which the secret cancels. -/
def normalForm (D : Pair → World.rom.Distinguisher (Common.Vec 8 Fq)) (a : Square × Mat) (b : Pair) : P Prop :=
  if Injective a.1.app then do
    D (fun i => b.1 i % 64, fun i => b.2 i % 64) (← sample (Common.unif Rho), cancelling a)
      (image (cancelling a) (fun i => b.1 i / 64, fun i => b.2 i / 64))
  else pure False
/-- The advantages at this end under the price of the step to the grid, for the key-only forger `B`. The solver for SelfTargetMSIS is that of `ToGrid`, and it reads no real number. -/
def hardnessContinuous {ρ : Row} (U : PieceSet ρ) (B : Deal ρ → KeyOnly.Public → P (Bytes × Sig)) : ℝ :=
  let σ : ℝ × ℝ := (ρ.grid.1, ρ.grid.2)
  gridStep ρ ((1 + 2⁻¹ ^ 14) * (|continuousMlwe (narrower σ) rounding
    (normalForm fun r a b => do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2))| +
      World.rom.stmsis87 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) B)))

/-- **The link for search games.** Let `y` bound the chance that a test of grid MLWE accepts a uniform vector. Then the link costs a factor on the sum of the
advantage and `y`. -/
def GridLink : Prop := ∀ (σ : ℝ × ℝ) (D : Pair → World.rom.Distinguisher (Common.Vec 8 Fq)) (y : ℝ), 2⁻¹ ≤ σ.1 → 2⁻¹ ≤ σ.2 →
  Pr (do let a ← sample (Common.unif (Rho × Mat)); let x ← sample (onGrid σ); D x.1 a (← sample (Common.unif _))) ≤ y →
  gridMlwe σ D + y ≤ (1 + 2⁻¹ ^ 14) * (|continuousMlwe (narrower σ) rounding (normalForm D)| + y)
/-- **The price of the step to the grid and of the link together.** At an advantage of `2⁻¹⁹²` or more it is at most 0.02 bit, as for the step alone. -/
def LinkCost : Prop := ∀ (ρ : Row) (x : ℝ), 0 ≤ x → gridStep ρ ((1 + 2⁻¹ ^ 14) * x) ≤ 2 ^ (0.02 : ℝ) * max (2⁻¹ ^ 192) x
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
