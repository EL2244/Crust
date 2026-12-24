import Graupel.Proof.RangeBase
open Common
noncomputable section
namespace Graupel.Proof.Zero
open Classical Finset Function MeasureTheory ProbabilityTheory
open Graupel.Reshare.Range (chance chance_eq mean_each_succ)
open scoped ENNReal
variable {α : Type}

theorem mean_each_pow (n : ℕ) (p : PMF α) (g : α → ℝ≥0∞) : mean (each n fun _ => p) (fun v => ∏ i, g (v i)) = mean p g ^ n := by
  induction n with
  | zero => show mean (PMF.pure Fin.elim0) _ = _; simp
  | succ n ih =>
    rw [mean_each_succ]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mean_mul, ih]
    rw [show (fun b => g b * mean p g ^ n) = fun b => mean p g ^ n * g b from funext fun b => mul_comm _ _, mean_mul, pow_succ]
end Graupel.Proof.Zero
