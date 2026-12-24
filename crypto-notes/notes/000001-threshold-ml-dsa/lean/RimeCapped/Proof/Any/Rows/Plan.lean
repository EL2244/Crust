import RimeCapped.Statement.Any.Rows
import RimeCapped.Proof.Rows.Plan
/-! # Inner claims on the nineteen rows -/
namespace RimeCapped.Any.Rows
open Real MeasureTheory ProbabilityTheory Common

/-- Few matrices are not good, and the error of narrowing is small. -/
def Smooth : Prop := ∀ r ∈ rows, ∀ (t : Tests r) n f,
  mean (unif Mat) (fun A => ind ¬ Good (r.row t) (r.choice n f) A) ≤ .ofReal (1 / 2 ^ 300)
def Narrow : Prop := ∀ (r : Ints) n f, 0 ≤ (r.choice n f).narrow ∧ (r.choice n f).narrow ≤ 1 / 2 ^ 32
/-- The bounds on the normalisers. -/
def Coarse : Prop := ∀ r ∈ rows, ∀ t : Tests r, let ρ := r.row t
  ((∀ a, normaliser ρ.dA ρ.VA a ≤ ρ.NA) ∧ 0.06 ≤ (16 * ρ.L / (q * ρ.NA)) ^ 1536) ∧
  (∀ v, ρ.VA - ρ.η * ρ.VB ≤ v → ∀ a, normaliser ρ.dA v a ≤ ρ.NA') ∧ 0.06 ≤ (16 * ρ.L / (q * ρ.NA')) ^ 1536
def Fine : Prop := ∀ r ∈ rows, ∀ t : Tests r, let ρ := r.row t
  0 < ρ.NB ∧ ∀ e ∈ [0, ρ.η], ∀ a, (1 + 1 / 2 ^ 20) * normaliser ρ.dB (ρ.fineVar e) a ^ (6 * ρ.m) ≤ ρ.NB ^ (6 * ρ.m)
/-- All rests have the variance m₀. -/
def Rests : Prop := ∀ r ∈ rows, ∀ (t : Tests r) C i (S : Signers (r.sharing t C)), i ∈ S.1 → restVar i S = r.shape.m0
/-- The levels rise, and the rates meet the condition of Lemma 1. -/
def Levels : Prop := ∀ r ∈ rows, ∀ (t : Tests r) n f, let ρ := r.row t; let κ := r.choice n f
  ∀ z < 40, ρ.level z ≤ ρ.level (z + 1) ∧ 0 < κ.p z ∧ κ.p z ≤ 1 ∧
    binomial ρ.nc (ρ.count z) (κ.p z) * min 1 (meanRate ρ (ρ.level z) / κ.p z) ≤ 1 / 2 ^ (130 + r.shape.ℓ)
/-- The rate at the last level. -/
def Top : Prop := ∀ r ∈ rows, ∀ t : Tests r,
  ((r.shape.N - r.T + 1 : ℕ) : ℝ) * (2 ^ r.shape.ℓ * (8 * r.Qa * topRate (r.row t))) ≤ 1 / 2 ^ 126
/-- The clipped mass at the last level. -/
def Clip : Prop := ∀ r ∈ rows, ∀ (t : Tests r) n f, (r.choice n f).clip (r.row t).M ((r.row t).level 40) ≤ 1 / 2
/-- A bound on Λ_s + Λ₀. -/
def side (r : Ints) : ℚ :=
  2 ^ (r.shape.N - r.T + 1) * (2816 / 2 ^ 80) + (r.shape.N - r.T + 1 : ℕ) * r.Qa / 2 ^ 59 + 1 / 2 ^ 98
/-- Λ/a. -/
def Costs : Prop := ∀ r ∈ rows, ∀ (t : Tests r) C n f,
  loss (r.sharing t C) (r.choice n f) / (r.choice n f).a ≤ r.shown.factor * log 2 - side r
end RimeCapped.Any.Rows
