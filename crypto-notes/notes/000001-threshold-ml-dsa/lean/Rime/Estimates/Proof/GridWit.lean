import Rime.Estimates.Model.Rows
import Rime.Estimates.Statement.Grid
noncomputable section
namespace Rime.Estimates.Grid
open Real
open scoped ENNReal

/-- The deviations of grid MLWE as the proof of the variants prints them. The row with T = 6 is 6 of 9. -/
def priced (ρ : Row) : ℚ × ℚ := if ρ.t = 6 then (726 / 100, 1480 / 1000) else (717 / 100, 1470 / 1000)
/-- At each row with Gaussian pieces the deviations lie at these values or at most 0.001 above them. -/
def Priced : Prop := ∀ ρ ∈ rows, ∀ a b, ρ.dist = .gauss a b → let V := widths a b ρ.family; let w := priced ρ
  ((w.1 : ℝ) ^ 2 ≤ V.1 ∧ V.1 ≤ (w.1 + 1 / 1000) ^ 2) ∧ (w.2 : ℝ) ^ 2 ≤ V.2 ∧ V.2 ≤ (w.2 + 1 / 1000) ^ 2
def vars : PieceDist → ℕ × ℕ | .gauss a b => (a, b) | .uniform => (0, 0)
theorem widths_priced : Priced := fun ρ h a b e => by
  have := (by decide +kernel : ∀ ρ ∈ rows, ρ.dist ≠ .uniform → let w := priced ρ; let v := vars ρ.dist
    (w.1 ^ 2 ≤ left 1 v.1 (block1 ρ.family) ∧ left 1 v.1 (block1 ρ.family) ≤ (w.1 + 1 / 1000) ^ 2) ∧
      w.2 ^ 2 ≤ left 4 v.2 (block2 ρ.family) ∧ left 4 v.2 (block2 ρ.family) ≤ (w.2 + 1 / 1000) ^ 2) ρ h (by simp [e])
  rw [e] at this
  dsimp only [widths, vars] at this ⊢
  have a := (Rat.cast_le (K := ℝ)).2 this.1.2; have b := (Rat.cast_le (K := ℝ)).2 this.2.2; push_cast at a b
  exact ⟨⟨by exact_mod_cast this.1.1, a⟩, by exact_mod_cast this.2.1, b⟩
end Rime.Estimates.Grid
