import RimeCapped.Levers.Statement.Rows
import RimeCapped.Levers.Proof.Plan
import RimeCapped.Proof.Rows.All
/-! # Inner claims on rows 33 to 36 -/
namespace RimeCapped.Levers.Rows
open Real Finset Common Num

/-- Few matrices are not good. -/
def Smooth : Prop := ∀ r ∈ rows, ∀ (t : Programs r) n f,
  mean (unif Mat) (fun A => ind ¬ Good (r.row t) (r.choice n f) A) ≤ .ofReal (1 / 2 ^ 300)
/-- The bounds on the normalisers. -/
def Coarse : Prop := ∀ r ∈ rows, ∀ t : Programs r, let ρ := r.row t
  ∀ x ∈ [(0, ρ.Ns), (ρ.η, ρ.Ns')], (∀ p a, normaliser (ρ.dA p) (ρ.byRow ρ.VA ρ.VW p - x.1 * ρ.VB) a ≤ x.2 p) ∧
    0.06 ≤ ∏ p, 16 * ρ.Ls p / (q * x.2 p)
def Fine : Prop := ∀ r ∈ rows, ∀ t : Programs r, let ρ := r.row t
  0 < ρ.NB ∧ ∀ e ∈ [0, ρ.η], ∀ a, (1 + 1 / 2 ^ 20) * normaliser ρ.dB (ρ.fineVar e) a ^ ρ.nR ≤ ρ.NB ^ ρ.nR
/-- The levels rise, and the rates meet the condition of the key check. -/
def Levels : Prop := ∀ r ∈ rows, ∀ (t : Programs r) n f, let ρ := r.row t; let κ := r.choice n f
  ∀ z < 40, ρ.level z ≤ ρ.level (z + 1) ∧ 0 < κ.p z ∧ κ.p z ≤ 1 ∧
    binomial ρ.nc (ρ.count z) (κ.p z) * min 1 (meanRate ρ (ρ.level z) / κ.p z) ≤ 1 / 2 ^ 130
/-- The rate at the last level. -/
def Last : Prop := ∀ r ∈ rows, ∀ t : Programs r, 8 * (r.ng * r.Qa : ℝ) * topRate (r.row t) ≤ 1 / 2 ^ 126
/-- The clipped mass at the last level, and Λ/a. -/
def Costs : Prop := ∀ r ∈ rows, ∀ (t : Programs r) n f, let ρ := r.row t; let κ := r.choice n f
  κ.clip ρ.M (ρ.level 40) ≤ 1 / 2 ∧ loss ρ κ / κ.a ≤ r.shown.factor * log 2 - 1 / 2 ^ 23

/-- The error of narrowing and the factor e₁ read only choices that all rows share. -/
def bare : RimeCapped.Ints := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
theorem narrow (r : Ints) (n f : ℝ) : 0 ≤ (r.choice n f).narrow ∧ (r.choice n f).narrow ≤ 1 / 2 ^ 32 := by
  have e : (r.choice n f).narrow = (bare.choice n f).narrow := by simp only [Choice.narrow, Ints.choice, RimeCapped.Ints.choice]
  exact e ▸ RimeCapped.Rows.narrow bare n f
theorem e1_near (r : Ints) (n f : ℝ) : 1 ≤ (r.choice n f).e1 ∧ (r.choice n f).e1 - 1 ≤ 1 / 2 ^ 300 := by
  have e : (r.choice n f).e1 = (bare.choice n f).e1 := by simp only [Choice.e1, Ints.choice, RimeCapped.Ints.choice]
  exact e ▸ RimeCapped.Rows.e1_near bare n f
theorem offers_nonneg (ρ : Row) : 0 ≤ offers ρ := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
theorem counts_pos : ∀ r ∈ rows, 0 < r.ng ∧ 0 < r.nk ∧ 0 < r.L ∧ 0 < r.L0 ∧ 0 < r.L' := by decide
/-- A product over places of a value that reads the row alone. -/
theorem prod_byRow {r : Ints} (t : Programs r) (a b : ℝ) : ∏ p, (r.row t).byRow a b p = a ^ 1280 * b ^ 256 := by
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp only [Row.byRow, Negacyclic.divNat_pair, Scored, prod_const, card_univ, Fintype.card_fin, Fin.prod_univ_six]
  simp; ring
end RimeCapped.Levers.Rows
