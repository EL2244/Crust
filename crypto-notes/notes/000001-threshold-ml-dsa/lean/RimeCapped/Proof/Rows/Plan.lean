import RimeCapped.Statement.Rows
import RimeCapped.Proof.Rows.Num
/-! # Inner claims on the rows, and the program for two Gaussian integrals -/
namespace RimeCapped.Rows
open Real MeasureTheory ProbabilityTheory Common Num

/-- Few matrices are not good. -/
def Smooth : Prop := ∀ r ∈ rows, ∀ (t : Tests r) n f,
  mean (unif Mat) (fun A => ind ¬ Good (r.row t) (r.choice n f) A) ≤ .ofReal (1 / 2 ^ 300)
/-- The bounds on the normalisers. -/
def Coarse : Prop := ∀ r ∈ rows, ∀ t : Tests r, let ρ := r.row t
  ∀ x ∈ [(0, ρ.NA), (ρ.η, ρ.NA')], (∀ a, normaliser ρ.dA (ρ.VA - x.1 * ρ.VB) a ≤ x.2) ∧ 0.06 ≤ (16 * ρ.L / (q * x.2)) ^ 1536
def Fine : Prop := ∀ r ∈ rows, ∀ t : Tests r, let ρ := r.row t
  0 < ρ.NB ∧ ∀ e ∈ [0, ρ.η], ∀ a, (1 + 1 / 2 ^ 20) * normaliser ρ.dB (ρ.fineVar e) a ^ (6 * ρ.m) ≤ ρ.NB ^ (6 * ρ.m)
/-- The levels rise, and the rates meet the condition of Lemma 3. -/
def Levels : Prop := ∀ r ∈ rows, ∀ (t : Tests r) n f, let ρ := r.row t; let κ := r.choice n f
  ∀ z < 40, ρ.level z ≤ ρ.level (z + 1) ∧ 0 < κ.p z ∧ κ.p z ≤ 1 ∧
    binomial ρ.nc (ρ.count z) (κ.p z) * min 1 (meanRate ρ (ρ.level z) / κ.p z) ≤ 1 / 2 ^ 130
/-- The rate at the last level. -/
def Top : Prop := ∀ r ∈ rows, ∀ t : Tests r, 8 * (r.Qa : ℝ) * topRate (r.row t) ≤ 1 / 2 ^ 126
/-- The error of narrowing. -/
def Narrow : Prop := ∀ (r : Ints) n f, 0 ≤ (r.choice n f).narrow ∧ (r.choice n f).narrow ≤ 1 / 2 ^ 32
/-- The clipped mass at the last level, and Λ/a. -/
def Costs : Prop := ∀ r ∈ rows, ∀ (t : Tests r) n f, let ρ := r.row t; let κ := r.choice n f
  κ.clip ρ.M (ρ.level 40) ≤ 1 / 2 ∧ loss ρ κ / κ.a ≤ r.shown.factor * log 2 - 1 / 2 ^ 23

/-! ## Two integrals at the squared length v and the logarithm l of M, for ζ' = 2^-8 -/
/-- Steps of the continued fraction 1/(x + 2/(x + 3/(x + ...))), from the inside. -/
def inward (x : ℚ) : ℕ → ℚ → ℚ
  | 0, t => t
  | k + 1, t => fix ((k + 1 : ℕ) / (x + t)) (inward x k)
/-- An upper bound on the slope s = ν/√(1 - ζ'), a lower bound on the place x = (l - v/2)/s, and an upper bound on the normal density at x. -/
def slopeUp (v : ℚ) : ℚ := sqrtUp (256 * v / 255)
def placeDown (v l : ℚ) : ℚ := mkRat ((l - v / 2) / slopeUp v * 2 ^ 40).floor (2 ^ 40)
def densityUp (v l : ℚ) : ℚ := expUp (-((l - v / 2) ^ 2 * 255 / (512 * v))) * 0.39894228040144
def plusUp (v l : ℚ) : ℚ := fix (slopeUp v) fun s => fix (placeDown v l) fun x => fix (inward x 41 0) fun t =>
  up (s * densityUp v l * (t / (x + t)))
def bendUp (v l a : ℚ) : ℚ := fix (a * slopeUp v) fun b => fix (placeDown v l) fun x => fix (inward x 41 0) fun t =>
  up (densityUp v l * (1 / (x + b + inward (x + b) 10 0) + (b * t - 1) / (x + t)))
/-- The mean of the positive part of Θ, and the integral in the cost of a release. -/
def Tails : Prop := ∀ (κ : Choice) (v l a : ℚ), κ.ζ' = 1 / 2 ^ 8 → κ.a = a → 0 ≤ a → 0 < v → 0 < placeDown v l →
  ∫ z, max (κ.wide (exp l) √v z) 0 ∂gaussianReal 0 1 ≤ plusUp v l ∧
  ∫ z, (let y := κ.wide (exp l) √v z; if 0 < y then exp (-κ.a * y) - 1 + κ.a * y else 0) ∂gaussianReal 0 1 ≤ bendUp v l a
end RimeCapped.Rows
