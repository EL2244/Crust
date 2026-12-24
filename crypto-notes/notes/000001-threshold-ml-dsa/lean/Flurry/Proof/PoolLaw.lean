import Flurry.Proof.PoolOne
import Flurry.Proof.Base.BaseOra
import Common.Dist
import Common.Prog
import Common.Tools.Mean
import Common.HintMlwe.Proof.Sample
import Common.Tools.GaussBand
import Common.MLDSA
import Common.Tools.GaussVec
import Common.Tools.GaussTheta
/-! # The pool: a nonce beside a sum of nonces, against the sum drawn first, on whole vectors -/
noncomputable section
open Common
namespace Flurry.Pool
open Classical Finset Function Gauss Real
open scoped ENNReal

theorem cons_add {m : ℕ} (a b : ℤ) (u v : Fin m → ℤ) :
    (Fin.cons a u + Fin.cons b v : Fin (m + 1) → ℤ) = Fin.cons (a + b) (u + v) := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
/-- A bound on one coordinate holds for m coordinates at the m-th power. -/
theorem block {p p' q q'' : PMF ℤ} {q' : ℤ → PMF ℤ} {c : ℝ≥0∞}
    (h : ∀ f : ℤ → ℤ → ℝ≥0∞, mean p (fun x => mean p' fun y => f x (y + x)) ≤
      c * mean q fun r => mean (q' r) fun v => mean q'' fun u => f (u + v) r) (m : ℕ)
    (F : (Fin m → ℤ) → (Fin m → ℤ) → ℝ≥0∞) :
    mean (each m fun _ => p) (fun x => mean (each m fun _ => p') fun y => F x (y + x)) ≤
      c ^ m * mean (each m fun _ => q) fun r => mean (each m fun k => q' (r k)) fun v =>
        mean (each m fun _ => q'') fun u => F (u + v) r := by
  induction m with
  | zero => simp only [each, mean_pure', pow_zero, one_mul]; exact le_of_eq (by congr 1 <;> exact Subsingleton.elim ..)
  | succ m ih =>
    simp only [HintMlwe.mean_each_succ, cons_add, Fin.cons_zero, Fin.cons_succ]
    simp only [mean_comm (each m fun _ => p) p', mean_comm (each m fun _ => q) (q' _), mean_comm (each m _) q'']
    refine (mean_mono _ fun x _ => mean_mono _ fun y _ =>
      ih fun a b => F (Fin.cons x a) (Fin.cons (y + x) b)).trans ?_
    simp only [mean_mul]
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_right (h fun x r => mean (each m fun _ => q) fun b => mean (each m fun k => q' (b k)) fun v =>
      mean (each m fun _ => q'') fun u => F (Fin.cons x (u + v)) (Fin.cons r b)) _
theorem ratio_pow : ENNReal.ofReal ratio ^ (5 * 256) * ENNReal.ofReal ratio ^ (6 * 256) ≤ .ofReal (exp (1 / 2 ^ 98)) := by
  rw [← pow_add, ← ENNReal.ofReal_pow ratio_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ratio ^ (5 * 256 + 6 * 256) = exp (3 * Gauss.logBand 2 2816) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, exp_nat_mul, Gauss.exp_logBand (by norm_num), ratio, ← div_pow, ← pow_mul, ← pow_mul]
  rw [e, exp_le_exp]
  have h1 : (2 : ℝ) ^ (-(100.4 : ℝ)) ≤ (2 : ℝ) ^ (-((100 : ℕ) : ℝ)) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [rpow_neg two_pos.le, rpow_neg two_pos.le, rpow_natCast, ← rpow_neg two_pos.le] at h1
  have := Gauss.logBand_two_le.trans h1
  have : (3 : ℝ) * (2 ^ 100)⁻¹ ≤ 1 / 2 ^ 98 := by norm_num
  linarith
theorem pair (ρ : Row) {a1 a2 : ℝ} (h1 : 3 ≤ a1) (h2 : 3 ≤ a2) (hw : Splits a1 ρ.σ1 ∧ Splits a2 ρ.σ2) {g : ℕ} (hg : 1 ≤ g)
    (F : Pair → Pair → ℝ≥0∞) :
    mean (ρ.wide 1) (fun x => mean (ρ.wide g) fun y => F x (y + x)) ≤
      .ofReal (exp (1 / 2 ^ 98)) * mean (ρ.wide (g + 1)) fun r => mean (rest ρ.σ1 a1 g r.1) fun v1 =>
        mean (rest ρ.σ2 a2 g r.2) fun v2 => mean (gauss₂ a1 a2) fun u => F (u + (v1, v2)) r := by
  simp only [Row.wide, Gauss.mean_gauss₂, rest, Prod.mk_add_mk]
  refine le_trans ?_ (mul_le_mul_left ratio_pow _)
  calc _ = mean (each (5 * 256) fun _ => gauss (ρ.σ1 * √(1 : ℕ))) fun x1 =>
        mean (each (5 * 256) fun _ => gauss (ρ.σ1 * √g)) fun y1 =>
        mean (each (6 * 256) fun _ => gauss (ρ.σ2 * √(1 : ℕ))) fun x2 =>
        mean (each (6 * 256) fun _ => gauss (ρ.σ2 * √g)) fun y2 => F (x1, x2) (y1 + x1, y2 + x2) :=
        congrArg _ (funext fun _ => mean_comm ..)
    _ ≤ _ := mean_mono _ fun x1 _ => mean_mono _ fun y1 _ =>
        block (one h2 hw.2 hg) (6 * 256) fun a b => F (x1, a) (y1 + x1, b)
    _ ≤ _ := by
      simp only [mean_mul]
      rw [mul_comm (_ ^ (5 * 256)), mul_assoc]
      refine mul_le_mul_right ((block (one h1 hw.1 hg) (5 * 256) fun a b =>
        mean (each (6 * 256) fun _ => gauss (ρ.σ2 * √(g + 1 : ℕ))) fun r2 =>
        mean (each (6 * 256) fun k => gauss √(ρ.σ2 ^ 2 * g / (g + 1) - a2 ^ 2) (r2 k / (g + 1))) fun v2 =>
        mean (each (6 * 256) fun _ => gauss a2) fun u2 => F (a, u2 + v2) (b, r2)).trans_eq ?_) _
      refine congrArg _ (congrArg _ (funext fun r1 => ?_))
      refine Eq.trans ?_ (mean_comm ..)
      refine congrArg _ (funext fun v1 => (mean_comm ..).trans (congrArg _ (funext fun r2 => mean_comm ..)))
end Flurry.Pool
