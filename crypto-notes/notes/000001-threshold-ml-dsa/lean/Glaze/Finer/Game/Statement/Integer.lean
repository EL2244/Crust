import Glaze.Finer.Game.Statement.Closed
-- A copy of `Glaze.Game.Statement.Integer` for cells of 11 bits and more signers.
/-! # Glaze at `T < N`: an end at MLWE with an integer secret

Lemma E5 of proofs/rime-variants.md, taken in normal form and straight to the grid. A Gaussian integer of a smaller deviation plus a Gaussian value on the grid
`ℤ/64` is near a Gaussian value on the grid, and its fraction is that of the added value. So the bounds on forgery also end at MLWE whose secret and error are
discrete Gaussians on the integers, with nothing shown beside the sample. The reduction draws exactly and reads no real number.

**What the link covers.** It serves tests that rarely accept a uniform vector, as a forger's test does. If `y` bounds that chance, it adds `1.15 y` to the advantage,
so it says nothing for a test whose chance is 0.47 or more. It does not reduce one decision problem to the other: read in that way, the map adds about `2^-8.6` (computed).

**The price.** The factor 2.15 stands on both lattice terms. With `R = 1.18` the whole factor is under `2^1.78` (computed), where `Closed` has `2^0.67`. A finer count would give 1.35
to 1.46 in place of 2.15 (computed). The deviations fall to 7.15 and 1.22, where the standard has 2.58 on both parts. This MLWE is not the instance of ML-DSA-65, and
proofs/rime-variants.md prices it 3.8 bits under the instance at 7.2 and 1.475 (estimated), which with the factor is about 4.5 bits under a stock key at `R =
1`. Its hardness bounds the terms on the grid,
so this end changes the form of the assumption and adds no security. The limits of the bounds on the grid hold for it, and no control shows a test that wins this problem.

The claims here have a dealt key. `Statement/IntegerKeys` has this end for key generation. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

/-- **The reduction** from a secret of the deviations `w`. It draws a value on the grid with the variances `σ² - w²`, shows its fraction, and adds the image of its
integer part. -/
def widened (σ w : ℝ × ℝ) (D : Pair → World.rom.Distinguisher (Common.Vec 6 Fq)) : World.rom.Distinguisher (Common.Vec 6 Fq) := fun a t => do
  let x ← sample (onGrid (√(σ.1 ^ 2 - w.1 ^ 2), √(σ.2 ^ 2 - w.2 ^ 2))); D x.1 a (t + image a.2 x.2)
/-- The advantages at this end, for the key-only forger `B`. The solver for SelfTargetMSIS is that of `ToGrid`. -/
def hardnessInteger {ρ : Row} (U : PieceSet ρ) (B : Deal ρ → Public → P (Bytes × Sig)) : ℝ :=
  let σ : ℝ × ℝ := (ρ.grid.1, ρ.grid.2)
  gridStep ρ (2.15 * (|World.rom.mlwe (gauss₂ 7.15 1.22)
    (widened σ (7.15, 1.22) fun r a b => do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2))| +
      World.rom.stmsis65 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) B)))

/-- **The link.** Let `y` bound the chance that a test of grid MLWE accepts a uniform vector. Then the link costs a factor on the sum of the advantage and `y`. -/
def IntegerLink : Prop := ∀ ρ ∈ rows, ρ.T < ρ.N → let σ : ℝ × ℝ := (ρ.grid.1, ρ.grid.2)
  ∀ (D : Pair → World.rom.Distinguisher (Common.Vec 6 Fq)) (y : ℝ),
  Pr (do let a ← sample (Common.unif (Rho × Mat)); let x ← sample (onGrid σ); D x.1 a (← sample (Common.unif _))) ≤ y →
  gridMlwe σ D + y ≤ 2.15 * (|World.rom.mlwe (gauss₂ 7.15 1.22) (widened σ (7.15, 1.22) D)| + y)
/-- For each forger, the advantages on the grid are at most those at this end. So each bound that rises with `hardness` holds with `hardnessInteger` in its place. -/
def EndsAtIntegers : Prop := ∀ (Γ : Setting) (U : PieceSet Γ.ρ) B, Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → hardness U B ≤ hardnessInteger U B
/-- **The bound in print ends at MLWE with an integer secret.** -/
def PrintedInteger : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Specified n → C ⊆ U.1 → Counted₃ n A → n.total ≤ 2 ^ 180 → Γ.ρ.T < Γ.ρ.N →
  advantage₃ C n Qr A ≤ n.inPrint Qr (hardnessInteger U (solver C n Qr U j A))
/-- **The same with all choices made.** -/
def ClosedInteger : Prop := AtCounts fun Γ n => Γ.ρ.T < Γ.ρ.N → ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  advantage₃ C n Qr A ≤ n.inPrint Qr (hardnessInteger U (solver C n Qr U j A))

end Glaze.Game
