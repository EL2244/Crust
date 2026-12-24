import Common.Hops.Game
import Common.Tools.GaussTheta
import Rime.Model.Functions
/-! # Suite 7: grid MLWE, and the map from it to the estimates

A bare estimate holds the hidden piece and its noise, with the known pieces taken off. A list l gives the two
variances of each noise. This module defines grid MLWE (gm), the law of the piece given the bare estimates, and the
map from an instance of grid MLWE to the estimates and the image of the piece. These are Lemmas E1 and E2 of the proof
of the variants.

Grid MLWE is not ML-DSA-65's instance and stands in no standard. At the rows of suite 7 its deviations are 7.17 and
1.470, and 7.26 and 1.480 at 6 of 9 (Grid.Priced). Its link to MLWE with continuous errors (Lemma E4) is in Lean for Glaze's definition of the problem (Glaze.Game.Decision.Main.link), and no claim carries it to gm.
All laws are exact: the map draws 2,816 values from the normalised weights of step, each a law on up to 11 integers,
with no sampler. The sampler of proofs/rime-variants.md works by rejection and adds 2^-304 to the bound there, and neither its work nor this
term appears here. -/
noncomputable section
namespace Rime.Estimates.Grid
open Classical Common
open Finset (univ)
open scoped ENNReal

section
variable {n : ℕ} (i vp : ℕ) (U : Fin n → ℕ)
/-- The variance of a coefficient of the piece given all bare estimates, in a part with the scale i, the prior variance
vp/256 and the variances U of the noises. -/
def post : ℚ := (256 / vp + ∑ k, (i ^ 2 / U k : ℚ))⁻¹
/-- The variance that the map adds: the largest squared weight of an estimate, and at least 2^-10. -/
def gap : ℚ := univ.fold max (1 / 1024) fun k => (i * post i vp U / U k : ℚ) ^ 2
/-- The variance of grid MLWE in this part. -/
def left : ℚ := post i vp U - gap i vp U
/-- One coefficient of each bare estimate, with that coefficient of the piece. -/
def joint : PMF ((Fin n → ℤ) × ℤ) := do
  let s ← gauss √(vp / 256); let z ← each n fun k => gauss √(U k)
  pure (fun k => z k + i * s, s)
/-- The centre of the coefficient given the bare estimates y. -/
def centre (y : Fin n → ℤ) : ℝ := post i vp U * i * ∑ k, (y k : ℝ) / U k
/-- The map's draw of the estimates y and an integer j at the residue r. The weight is the true mass of y times a Gaussian
weight of variance gap at j - r/64 - centre y. -/
def step (r : ZMod 64) : PMF ((Fin n → ℤ) × ℤ) :=
  let w : (Fin n → ℤ) × ℤ → ℝ≥0∞ := fun x =>
    (joint i vp U).map (·.1) x.1 * .ofReal (Gauss.rho √(gap i vp U) (x.2 - r.val / 64 - centre i vp U x.1))
  if h : tsum w ≠ 0 ∧ tsum w ≠ ⊤ then .normalize w h.1 h.2 else pure 0
/-- The sums of Gaussian weights that one coefficient pays for, each as a count and a variance. -/
def terms : List (ℕ × ℚ) :=
  let v := post i vp U; let g := gap i vp U; let lo : ℚ := (univ.fold min 1024 U : ℕ)
  [(2, 4096 * (v - g) * g / v), (3, v), (1, g + vp / 256 - v), (1, lo / (lo + 1)), (2 * n, lo / 2)]
/-- The sum of the smoothing terms of one coefficient. -/
def loss : ℝ := ((terms i vp U).map fun p => p.1 * Gauss.delta √p.2).sum
end

/-- A secret modulo 64. -/
abbrev Residue := Vec 5 (ZMod 64) × Vec 6 (ZMod 64)
/-- The residue of s modulo 64. -/
def residue (s : Pair) : Residue := (fun c => s.1 c, fun c => s.2 c)
/-- An instance: the matrix, the residue and a vector. -/
abbrev Instance := Mat × Residue × Vec 6 Fq
/-- The secret of grid MLWE in units of 1/64: a discrete Gaussian at 4,096 times the variances V. -/
def secret (V : ℝ × ℝ) : PMF Pair := gauss₂ √(4096 * V.1) √(4096 * V.2)
/-- **Grid MLWE** at the variances V. The distinguisher gets A, the secret modulo 64, and the image of the secret or a
uniform vector. In units of the grid 1/64, the fraction of the secret is shown and its integer part is hidden. -/
def gm (V : ℝ × ℝ) (D : Instance → Closed Bool) : ℝ :=
  |odds (do let A ← sample (unif Mat); let s ← sample (secret V); D (A, residue s, image A s)) -
    odds (do let A ← sample (unif Mat); let s ← sample (secret V); D (A, residue s, ← sample (unif _)))|

abbrev block1 (l : List (ℕ × ℕ)) : Fin l.length → ℕ := (l[·].1)
abbrev block2 (l : List (ℕ × ℕ)) : Fin l.length → ℕ := (l[·].2)
variable (vp1 vp2 : ℕ) (l : List (ℕ × ℕ))
/-- The two variances of grid MLWE for a piece and a family of estimates. -/
def widths : ℝ × ℝ := (left 1 vp1 (block1 l), left 4 vp2 (block2 l))
/-- The bare estimates, each the scaled piece plus noise, with the hidden piece. -/
def hinted : PMF (List Pair × Pair) := do
  let s ← gauss₂ √(vp1 / 256) √(vp2 / 256); let z ← each l.length fun k => gauss₂ √l[k].1 √l[k].2
  pure (.ofFn fun k => z k + scaled s, s)
/-- The estimates and the shift j, drawn coefficient by coefficient from the residues alone. -/
def draw (r : Residue) : PMF (List Pair × Pair) := do
  let a ← each _ fun c => step 1 vp1 (block1 l) (r.1 c); let b ← each _ fun c => step 4 vp2 (block2 l) (r.2 c)
  pure (.ofFn fun k => (fun c => (a c).1 k, fun c => (b c).1 k), (fun c => (a c).2, fun c => (b c).2))
/-- The map from an instance (A, r, b) to the estimates and the vector (b - image r)/64 + image j. -/
def toHints (x : Instance) : PMF (List Pair × Vec 6 Fq) := (draw vp1 vp2 l x.2.1).map fun d =>
  (d.1, (64 : Fq)⁻¹ • (x.2.2 - image x.1 (fun c => (x.2.1.1 c).val, fun c => (x.2.1.2 c).val)) + image x.1 d.2)
/-- The law of the map's estimates, which is not the true law. -/
def blind : PMF (List Pair) := (secret (widths vp1 vp2 l)).bind fun s => (draw vp1 vp2 l (residue s)).map (·.1)
/-- The sum of the losses of the 1,280 and 1,536 coefficients. -/
def total : ℝ := 1280 * loss 1 vp1 (block1 l) + 1536 * loss 4 vp2 (block2 l)
/-- The factor that the map costs, from the sum of the losses of all 2,816 coefficients. -/
def factor : ℝ := (1 - total vp1 vp2 l)⁻¹

/-- What the lemmas ask: each variance of the terms is positive, and the total loss is below 1. -/
def Sound : Prop := (∀ p ∈ terms 1 vp1 (block1 l) ++ terms 4 vp2 (block2 l), 0 < p.2) ∧ total vp1 vp2 l < 1
/-- Given the estimates, the coefficients of the piece are independent discrete Gaussians of variance post around centre. -/
def Posterior : Prop := ∀ (y : Fin l.length → Pair) s, hinted vp1 vp2 l (.ofFn y, s) = (hinted vp1 vp2 l).map (·.1) (.ofFn y) *
  ((∏ c, gauss √(post 1 vp1 (block1 l)) (centre 1 vp1 (block1 l) fun k => (y k).1 c) (s.1 c)) *
    ∏ c, gauss √(post 4 vp2 (block2 l)) (centre 4 vp2 (block2 l) fun k => (y k).2 c) (s.2 c))
/-- On a real instance, each pair of estimates and image has at most F times the mass that the map gives it. -/
def Covers (F : ℝ) : Prop := ∀ A x, (hinted vp1 vp2 l).map (fun h => (h.1, image A h.2)) x ≤
  .ofReal F * (secret (widths vp1 vp2 l)).bind (fun s => toHints vp1 vp2 l (A, residue s, image A s)) x
/-- On a uniform instance, the map gives estimates by the law blind, beside a uniform vector. -/
def Blinds : Prop := ∀ A, ((secret (widths vp1 vp2 l)).bind fun s => (unif _).bind fun b =>
  toHints vp1 vp2 l (A, residue s, b)) = (blind vp1 vp2 l).bind fun y => (unif _).map (y, ·)
/-- Both sides, for a program that reads A, the estimates and the image. -/
def Reduces (F : ℝ) : Prop := ∀ D : Mat × List Pair × Vec 6 Fq → Closed Bool,
  odds (do let A ← sample (unif Mat); let h ← sample (hinted vp1 vp2 l); D (A, h.1, image A h.2)) ≤
    F * (gm (widths vp1 vp2 l) (fun x => do D (x.1, ← sample (toHints vp1 vp2 l x))) +
      odds (do let A ← sample (unif Mat); let y ← sample (blind vp1 vp2 l); D (A, y, ← sample (unif _))))
/-- The four statements for each family of estimates that is Sound. -/
def Lemmas : Prop := ∀ vp1 vp2 l, Sound vp1 vp2 l → let F := factor vp1 vp2 l
  Posterior vp1 vp2 l ∧ Covers vp1 vp2 l F ∧ Blinds vp1 vp2 l ∧ Reduces vp1 vp2 l F
end Rime.Estimates.Grid
