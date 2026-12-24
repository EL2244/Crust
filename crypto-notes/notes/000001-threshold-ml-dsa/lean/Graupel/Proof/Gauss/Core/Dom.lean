import Common.Hops.Statement.Layers
import Common.Tools.Prog
import Graupel.Proof.Oracle.Lifted.Base
open Common.Hop
noncomputable section
namespace Graupel.Proof.Hops.Core
open Classical Function Graupel.Proof.Games Common
open scoped ENNReal
variable {I Q α β σ Z : Type} {R : Q → Type}

theorem avg_mono_on {p : PMF β} {f f' : β → ℝ≥0∞} (h : ∀ b ∈ p.support, f b ≤ f' b) : avg p f ≤ avg p f' := by
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hb : b ∈ p.support
  · exact mul_le_mul_right (h b hb) _
  · rw [(PMF.apply_eq_zero_iff p b).2 hb, zero_mul, zero_mul]
theorem avg_mono {p : PMF β} {f f' : β → ℝ≥0∞} (h : ∀ b, f b ≤ f' b) : avg p f ≤ avg p f' := avg_mono_on fun b _ => h b
theorem avg_mul (p : PMF β) (c : ℝ≥0∞) (f : β → ℝ≥0∞) : avg p (fun b => c * f b) = c * avg p f := by
  simp only [avg, ← ENNReal.tsum_mul_left, mul_left_comm]
theorem avg_add (p : PMF β) (f f' : β → ℝ≥0∞) : avg p (fun b => f b + f' b) = avg p f + avg p f' := by
  simp only [avg, mul_add, ENNReal.tsum_add]
theorem avg_const (p : PMF β) (c : ℝ≥0∞) : avg p (fun _ => c) = c := by
  simp only [avg, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem avg_bind' (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind p f φ
theorem avg_map (p : PMF β) (f : β → α) (φ : α → ℝ≥0∞) : avg (p.map f) φ = avg p fun b => φ (f b) := by
  rw [PMF.map, avg_bind']; simp only [comp, avg_pure]
theorem avg_le_of_le {p p' : PMF β} {c : ℝ≥0∞} (h : ∀ b, p b ≤ c * p' b) (f : β → ℝ≥0∞) : avg p f ≤ c * avg p' f := by
  simp only [avg, ← ENNReal.tsum_mul_left, ← mul_assoc]
  exact ENNReal.tsum_le_tsum fun b => mul_le_mul_left (h b) _
section
variable (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞)
theorem val_ret (a : α) (s : σ) : val h fin (.ret a) s = fin a s := avg_pure _ _
theorem val_draw (p : PMF β) (k : β → Prog Q R α) (s : σ) : val h fin (.draw p k) s = avg p fun b => val h fin (k b) s :=
  avg_bind' _ _ _
theorem val_ask (x : Q) (k : R x → Prog Q R α) (s : σ) :
    val h fin (.ask x k) s = avg (h x s) fun r => val h fin (k r.1) r.2 := avg_bind' _ _ _
end

end Graupel.Proof.Hops.Core
