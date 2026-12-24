import Ml87.Glaze.Centred.Game.Statement
import Ml87.Glaze.Common.Tools.GaussReject
-- A copy of `Glaze.Centred.Game.Statement.Grid` at the constants of ML-DSA-87.
/-! # Glaze at `T < N`: forgery reduces to grid MLWE and SelfTargetMSIS

Game 9 of the proof, with its lemma K, lemmas E1 to E3 of proofs/rime-variants.md and the Rényi form of the step in Corollary 3. The forger
sees all estimates, so the piece of `U` is a Gaussian around a known real centre. Grid MLWE has a secret of this kind, and `toOpen` turns its
instance into the open values and `t`. Grid MLWE is not ML-DSA-87's instance. Its deviations are about 1 and 0.66, or 1 and 1, where the
standard has 1.41 on both parts. It is an assumption of its own. Lemma E4 links it to MLWE with continuous errors of nearly these deviations on both
sides (`Statement/Continuous`, for tests that rarely accept a uniform vector). That problem is no standard instance either, and as an assumption it is
at least as strong. No claim links grid MLWE to integer errors, and the form with uniform reals on the other side gives no bound below the figures in
`Statement/Continuous`. The claims hold at the variances of the table and at those of key generation, which are rounded to 16 bits. The map draws exactly, and it
repeats each of 3,840 trials until the trial is kept, so its time is bounded in the mean only. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Gauss JointTest Function Classical
open Finset hiding image

/-- The secret of grid MLWE has Gaussian coefficients of deviations `σ` on the grid `ℤ/64`. This gives its fraction, in units of
`1/64`, and its integer part. -/
def onGrid (σ : ℝ × ℝ) : PMF (Pair × Pair) := (gauss₂ (64 * σ.1) (64 * σ.2)).map fun x =>
  ((fun i => x.1 i % 64, fun i => x.2 i % 64), (fun i => x.1 i / 64, fun i => x.2 i / 64))
/-- **Grid MLWE.** Given the matrix and the fraction, tell the image of the integer part from a uniform vector. -/
def gridMlwe (σ : ℝ × ℝ) (D : Pair → World.rom.Distinguisher (Common.Vec 8 Fq)) : ℝ := decides (onGrid σ) D

/-- The deviations `σ₀` of Table 3c. -/
def Row.grid (ρ : Row) : ℚ × ℚ := (0.9995, if ρ.width.2 = 1 then 0.9995 else 0.6622)
/-- **The price of the step to the grid**, the same on all rows. The Rényi divergence of order `2¹⁴` between the true values and those of the map is at most `2^-7.5`, at exact
and at rounded variances. A chance `x` after the step bounds the chance before it by Hölder's inequality. On the keys of widths 1 and 1 the proof in proofs/glaze.md pays the smaller
factor `exp (2^-14.6)` instead, and this form covers these keys too. -/
def gridStep (_ : Row) (x : ℝ) : ℝ := (Real.exp (2 ^ (-7.5 : ℝ)) * x) ^ (1 - 2⁻¹ ^ 14 : ℝ)
/-- The budget in a part where `ρ` is `x`: `x²` times the precisions of a piece, of the noise in `u₀` and of the noises of all groups inside a set of `m` parties. With exact
variances it is `1/α + 1/α₀ + ∑ C(m, g)/α_g`. -/
def Row.budget (ρ : Row) (x : ℚ) : ℚ := x ^ 2 * (1 / ρ.piece x + ρ.α₀.elim 0 (fun _ => 1 / ρ.var ∅ x) +
  ∑ g : Fin ρ.groups.length, ρ.m.choose (g + 1) / ρ.variance x ρ.groups[g])

variable {ρ : Row} (U : PieceSet ρ)
/-- The group has an estimate, and the estimate holds the piece of `U`. -/
def Holds (G : Finset (Party ρ)) : Prop := Disjoint U.1 G ∧ (ρ.noise G).isSome
abbrev Holder := {G // Holds U G}
/-- One coefficient of the *bare* estimates, each the piece of `U` plus a noise, in a part where `ρ` is `x`. -/
def bare (x : ℚ) : PMF (Holder U → ℤ) := do
  let s ← gauss √(ρ.piece x); indep fun G => (s + ·) <$> gauss √(ρ.var G.1 x)
/-- One trial for a coefficient with the fraction `r/64` and the deviation `σ` on the grid. It draws true bare estimates `y`, and an
integer `j` near `r/64` plus the centre of the piece given `y`. The variance of `j` is the gap between `x²` over the budget and `σ²`.
The bit says whether the trial is kept. `theta g u` is the sum of the Gaussian weights around `u`, which is largest at `u = 0`. -/
def trial (x : ℚ) (σ : ℝ) (r : ℤ) : PMF (((Holder U → ℤ) × ℤ) × Bool) := do
  let g := √(x ^ 2 / ρ.budget x - σ ^ 2)
  let y ← bare U x; let u : ℝ := r / 64 + (∑ G, y G / ρ.var G.1 x) * (x ^ 2 / ρ.budget x)
  pure ((y, ← gauss g u), ← biased (.ofReal (theta g u / theta g 0)))
/-- The first trial that is kept. -/
def kept (x : ℚ) (σ : ℝ) (r : ℤ) : PMF ((Holder U → ℤ) × ℤ) := (·.1) <$> given (trial U x σ r) (·.2)
/-- **The map.** From the fraction `r` alone it draws the open values and a shift `u`, and `t` is the vector of the instance plus the image
of `u`. The other pieces and the estimates that do not hold the piece of `U` come from a deal of its own. -/
def toOpen (r : Pair) : PMF (Deal ρ × Pair) := do
  let a ← each _ fun i => kept U ρ.width.1 ρ.grid.1 (r.1 i); let b ← each _ fun i => kept U ρ.width.2 ρ.grid.2 (r.2 i)
  let d ← deal ρ; let s := update d.piece U 0
  let o : Deal ρ := ⟨s, fun G => if h : Holds U G then
    ∑ V with Disjoint V.1 G, s V + (fun i => (a i).1 ⟨G, h⟩, fun i => (b i).1 ⟨G, h⟩) else d.estimate G⟩
  pure (o, (fun i => (a i).2, fun i => (b i).2) + o.secret)

/-- **At `T < N`, forgery reduces to grid MLWE and SelfTargetMSIS.** The solver for SelfTargetMSIS draws a fraction of its own. -/
def ToGrid : Prop := Each fun Γ n C U j A => Γ.ρ.T < Γ.ρ.N →
  let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2); let B := forger n C U j A
  advantage n C A ≤ n.bound Γ.ρ.m (gridStep Γ.ρ
    (gridMlwe σ (fun r a b => do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)) +
      World.rom.stmsis87 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) B)))
/-- **The budget** is at most 1 on each row. It is the sum of the precisions of the piece of `U` and of the noises on it, for each `U`. -/
def Budget : Prop := ∀ ρ ∈ rows, ∀ x ∈ [ρ.width.1, ρ.width.2], ρ.budget x ≤ 1 ∧
  ∀ U : PieceSet ρ, x ^ 2 * (1 / ρ.piece x + ∑ G : Holder U, 1 / ρ.var G.1 x) = ρ.budget x
/-- **The cost of the map.** Each trial is kept with a chance of at least `1/32`. -/
def Keeps : Prop := ∀ ρ ∈ rows, ρ.T < ρ.N → ∀ (U : PieceSet ρ) r,
  1 / 32 ≤ (trial U ρ.width.1 ρ.grid.1 r).map (·.2) true ∧ 1 / 32 ≤ (trial U ρ.width.2 ρ.grid.2 r).map (·.2) true
/-- **The price of the step in bits.** At an advantage of `2⁻¹⁹²` or more the step costs at most 0.02 bit. -/
def GridCost : Prop := ∀ (ρ : Row) (x : ℝ), 0 ≤ x → gridStep ρ x ≤ 2 ^ (0.02 : ℝ) * max (2⁻¹ ^ 192) x

end Glaze.Game
