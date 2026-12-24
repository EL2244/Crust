import Rime.Mldsa87.Proof.Figures.Bridge
import Rime.Proof.Box.OneJoinLaw
open Rime.Constants
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
theorem mean_coin {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) (F : Bool → ℝ≥0∞) :
    mean (coin r) F = .ofReal r * F true + .ofReal (1 - r) * F false := by
  have m : min (ENNReal.ofReal r) 1 = .ofReal r := min_eq_left (ENNReal.ofReal_le_one.2 h₁)
  have a : coin r true = .ofReal r := m
  have b : coin r false = .ofReal (1 - r) := by
    rw [ENNReal.ofReal_sub _ h₀, ENNReal.ofReal_one, ← m]; rfl
  rw [mean, tsum_fintype, Fintype.sum_bool, a, b]
theorem fails_law {φ : ℝ} (h₀ : 0 ≤ φ) (h₁ : φ ≤ 1) (K : ℕ) (A B : ℝ≥0∞) :
    mean (each K fun _ => coin φ) (fun f => if ∃ k, f k then A else B) =
      mean (coin (1 - (1 - φ) ^ K)) fun b => if b then A else B := by
  have p (K : ℕ) : 0 ≤ (1 - φ) ^ K ∧ (1 - φ) ^ K ≤ 1 := ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
  rw [mean_coin (by linarith [p K]) (by linarith [p K])]
  induction K with
  | zero =>
    show mean (PMF.pure _) _ = _
    simp
  | succ K ih =>
    rw [Rime.Core.Join.mean_each_succ, mean_coin h₀ h₁]
    have t (w : Fin K → Bool) : ∃ k, (Fin.cons true w : Fin (K + 1) → Bool) k := ⟨0, rfl⟩
    have f (w : Fin K → Bool) : (∃ k, (Fin.cons false w : Fin (K + 1) → Bool) k) ↔ ∃ k, w k := by simp [Fin.exists_fin_succ]
    simp only [t, f, if_true, mean_const, ih, Bool.false_eq_true, if_false]
    have q := p K
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith), ← add_assoc,
      ← add_mul, ← ENNReal.ofReal_add h₀ (mul_nonneg (by linarith) (by linarith))]
    congr 3 <;> ring
end Rime.Mldsa87.Box.Join
