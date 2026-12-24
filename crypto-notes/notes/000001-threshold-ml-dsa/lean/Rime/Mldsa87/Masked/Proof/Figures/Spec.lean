import Rime.Mldsa87.Masked.Proof.Box.NumbersSpec
import Rime.Mldsa87.Model.Rows
/-! # The masked form at ML-DSA-87: the figures of the lattice terms

This module gives, as formulas in a row's numbers, each figure that the bounds on the box of attempts and on the ideal
box read: the smoothing factor, the costs of a flag and of a released response in Rényi moments, the distances of the
samplers, and the chances of bad matrices, tables and cells. The facts on these figures hold for each row that passes
the test Row.Fine, which reads integers and fractions alone, and the 48 listed rows pass it. The test does not read K.
The length of c s in the norm of a nonce is √(2 Q / Z) for the energy Q of the challenge c and the integer share. -/
open Common Rime.Lemmas.GaussianHints Rime.Lemmas.Sampler
noncomputable section
namespace Rime.Mldsa87.MaskedForm
open Real Shared.Games
open Rime.Lemmas.GaussianHints (gP dBar)
namespace Constants
/-- What the figures read of a row. L is the specification's lnMZ, and lam its tilt. -/
structure Shape where (V Z L nom lam : ℕ) (off : ℤ)
def ofRow (ρ : Row) : Shape := ⟨ρ.V, ρ.Z, ρ.lnMZ, ρ.nom, ρ.tilt, ρ.off⟩
/-- The smoothing error of a good matrix. -/
def eps : ℝ := 2 ^ (-110 : ℤ)
/-- The smoothing factor (1 + ε) / (1 - ε). -/
def ec : ℝ := (1 + eps) / (1 - eps)
namespace Shape
variable (s : Shape)
/-- The rejection constant M, from lnMZ = Z ln M. -/
def M : ℝ := exp (s.L / s.Z)
/-- The ratio of the smoothing width to the width of a nonce. -/
def ω : ℝ := 941 / √s.V
/-- The cap on the energy, in units of nom, for a share that passes the key check and a challenge that passes the filter,
as a fraction. -/
def xe : ℚ := let m : ℚ := -s.off / (s.lam * 2 ^ 30); m + 78 / 457 * (5 - m) + 1 / 2 ^ 20
/-- The same cap as a real number. -/
def XE : ℝ := s.xe
/-- The length of c s in the norm of a nonce, for the energy Q. -/
def b (Q : ℝ) : ℝ := √(2 * Q / s.Z)
/-- This length at the cap on the energy. -/
def bmax : ℝ := s.b (s.XE * s.nom)
/-- The smoothing factor times M times the sum of two losses of the accept test: a bound on the mass that the cap at 1
clips at the length bmax, and the error d0 of the test's arithmetic. -/
def dbar (d0 : ℝ) : ℝ := dBar eps s.ω s.M d0 s.bmax
/-- The largest value, over energies up to the cap, of the cost gP of clipping at the order a, weighed by exp(-tilt X) at
the energy X nom. -/
def env (a : ℝ) : ℝ := ⨆ X : Set.Icc 0 s.XE, gP s.ω a s.M (s.b (X * s.nom)) * exp (-(s.lam * X))
/-- The part of gb that comes from clipping. The factor 8 (1 + 2^-74) pays for the pick among eight challenges on an even
table, and the factor in off comes from the key check. -/
def gbar (a : ℝ) : ℝ := 8 * ec * (1 + 2 ^ (-74 : ℤ)) * exp (1 / 2 ^ 13 - s.off / 2 ^ 30) * s.env a
end Shape

/-- A bound on the error of the accept test's arithmetic. -/
def _root_.Rime.Mldsa87.MaskedForm.Numbers.dMasked : ℝ := 2 ^ (-58 : ℤ)
/-- The cost of one flag: the moment of order a of the flag against a coin of bias 1/M is at most 1 + fF. -/
def fF (s : Shape) (a : ℝ) : ℝ := Lemmas.GaussianHints.fF eps s.ω a s.M Numbers.dMasked s.bmax
/-- The cost of one released response at the length b: the moment of order a of an accepted nonce against the Gaussian
around -c s, on the same coset, is at most 1 + fR. -/
def fR (s : Shape) (a b : ℝ) : ℝ := Lemmas.GaussianHints.fR eps s.ω a s.M Numbers.dMasked b
/-- The mean cost of a released response at a pick is at most M times this. -/
def gb (s : Shape) (a : ℝ) : ℝ := exp (2 * a * s.dbar Numbers.dMasked) * (s.gbar a + a ^ 2 * Numbers.dMasked ^ 2 * (ec * s.M * exp (s.bmax ^ 2) / 2))

/-- A bound on the Rényi divergence of order 16,384 of one sampled vector of 3,840 values from its exact law. It serves
nonces and pieces. -/
def vector : ℝ := 3840 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ)
/-- The same for one mask against the uniform law. -/
def mask : ℝ := 1792 * 2 ^ (-105.1 : ℝ)
/-- A bound on the probability that a draw of a nonce or of a piece fails. -/
def void : ℝ := 2 ^ (-119 : ℤ)
/-- A bound on the probability that a uniform matrix is not good. -/
def deltaA : ℝ := 2 ^ (-290 : ℤ)
/-- A bound on the probability that a uniform table is not even. -/
def deltaE : ℝ := 2 ^ (-250 : ℤ)
/-- A lower bound on the probability that an attempt has a pick, on an even table. -/
def p0 : ℝ := 0.987
/-- A bound on the probability that a given w₁ is among the eight strings of an attempt, if one signer's image is uniform. -/
def cell : ℝ := 2 ^ (-2600 : ℤ)

/-- The sampler takes these two variances, given as fractions: each is at least 1/4 and at most the cap of its part, and
the bits for 60 values fit a string of 7,616 bits. -/
def Fits (v₁ v₂ : ℕ × ℕ) : Prop :=
  3057 + 28 * (ladder v₁.1 v₁.2).sum + 32 * (ladder v₂.1 v₂.2).sum ≤ 7616 ∧
  (0 < v₁.2 ∧ v₁.2 ≤ 4 * v₁.1 ∧ v₁.1 ≤ 496 * 4 ^ 12 * v₁.2) ∧ 0 < v₂.2 ∧ v₂.2 ≤ 4 * v₂.1 ∧ v₂.1 ≤ 496 * 4 ^ 10 * v₂.2
/-- The sampler takes the variances of Gaussian pieces, in units of 1/256. Stock pieces need no test. -/
def FitsDist : PieceDist → Prop | .gauss a b => Fits (a, 256) (b, 256) | .uniform => True
/-- What the analysis of rejection asks: ω² ≤ 1/50, Z between 2^30 and 2^46, ln M between 1/128 and 1, and bmax above 0
and at most 1/8. -/
def Shape.Rejects (s : Shape) : Prop := 50 * 941 ^ 2 ≤ s.V ∧ 2 ^ 30 ≤ s.Z ∧ s.Z ≤ 2 ^ 46 ∧ s.L ≤ s.Z ∧ s.Z ≤ 128 * s.L ∧
  0 < s.xe * s.nom ∧ 2 * (s.xe * s.nom) / s.Z ≤ 1 / 64
/-- What the analysis of the key check asks of nom, tilt and off. -/
def Shape.Checks (s : Shape) : Prop := 0 < s.nom ∧ s.nom ≤ 2 ^ 60 ∧ 0 < s.lam ∧ s.lam ≤ 64 ∧ 0 < s.off + 5 * s.lam * 2 ^ 30
end Constants
open Rime.Mldsa87.MaskedForm.Constants
/-- The integer e of the accept test stays under 2^58 on values that the sampler can give and on shares in the range of
the key check. -/
def Row.Uncut (ρ : Row) : Prop := let w : ℤ := 60 * 2 ^ ρ.nb
  2 * ρ.L * (1792 * (bound (32 * ρ.V) 1 * w) + 8 * (2048 * (bound ρ.V 1 * w))) +
    (1792 * (w * w) + 2 * (2048 * (w * w))) + ρ.lnMZ < 2 ^ 58
/-- The test on a row under which the figures hold. -/
def Row.Fine (ρ : Row) : Prop := 1 ≤ ρ.t ∧ (ofRow ρ).Rejects ∧ (ofRow ρ).Checks ∧ ρ.Uncut ∧
  Fits (32 * ρ.V, 1) (ρ.V, 1) ∧ FitsDist ρ.dist

namespace Constants
/-- The figures of a row at the order a. -/
def _root_.Rime.Mldsa87.MaskedForm.Numbers.figMasked (ρ : Row) (a : ℝ) : Core.Figures :=
  ⟨Good, EvenTable, a, ec, deltaA, deltaE, p0, cell, vector, vector, fF (ofRow ρ) a, (ofRow ρ).M * gb (ofRow ρ) a⟩
/-- At each row that passes the test and each order from 2 on, the figures have the properties that the proofs on the box
of attempts and on the ideal box read. -/
def _root_.Rime.Mldsa87.MaskedForm.Numbers.HoldsMasked : Prop := ∀ ρ : Row, ρ.Fine → ∀ a, 2 ≤ a → (Numbers.figMasked ρ a).HoldsMasked ρ (ec - 1) (fR (ofRow ρ) a (ofRow ρ).bmax)
/-- The 48 listed rows pass the test. -/
def Rows : Prop := ∀ ρ ∈ rows, ρ.Fine
/-- The bounds void, for nonces and pieces, and mask hold. -/
def Samples : Prop := (∀ ρ : Row, ρ.Fine → (unif Strings).map (gaussianSample (32 * ρ.V, 1) (ρ.V, 1)) none ≤ .ofReal void ∧
    (unif Strings).map ρ.dist.draw none ≤ .ofReal void) ∧
  moment 16384 maskLaw (unif _) ≤ .ofReal (exp (16383 * mask))
def Claims : Prop := Numbers.HoldsMasked ∧ Rows ∧ Samples
/-- A control: the test refuses the first row with lnMZ, off, nb or V moved out of range. -/
def Refuses : Prop := ∀ ρ ∈ rows.head?, ¬ { ρ with lnMZ := 0 }.Fine ∧ ¬ { ρ with off := -2 ^ 40 }.Fine ∧ ¬ { ρ with nb := 20 }.Fine ∧
  ¬ { ρ with V := 44000000 }.Fine
end Constants
end Rime.Mldsa87.MaskedForm
