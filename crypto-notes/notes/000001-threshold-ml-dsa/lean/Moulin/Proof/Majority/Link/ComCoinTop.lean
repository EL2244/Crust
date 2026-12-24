import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.First.Mean.Base
import Moulin.Proof.Layer.Prim.Law
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.Maj.Com
open Classical Finset
open scoped ENNReal
open Common (avg Near)
open Common (odds)
open Shared.Gauss.Tool.Hyb (avg_add avg_const avg_mono avg_le_one val_le_one ind_le)
variable {α κ : Type}

theorem near_avg (μ : PMF κ) {a b : κ → ℝ≥0∞} {x e : ℝ} (ha : ∀ k, a k ≤ 1) (hb : ∀ k, b k ≤ 1) (hx : 0 ≤ x) (he : 0 ≤ e)
    (h : ∀ k ∈ μ.support, Near (a k).toReal (b k).toReal x e) : Near (avg μ a).toReal (avg μ b).toReal x e := by
  have fin {c : ℝ≥0∞} (h : c ≤ 1) : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
  have line (t : ℝ) (ht : 0 < t) : (avg μ a).toReal ≤ (1 + t) * ((avg μ b).toReal + e) + (1 + 1 / t) * x ^ 2 := by
    have step (k) (hk : k ∈ μ.support) : a k ≤ .ofReal (1 + t) * b k + .ofReal ((1 + t) * e + (1 + 1 / t) * x ^ 2) := by
      have h0 : 0 ≤ (b k).toReal + e := add_nonneg ENNReal.toReal_nonneg he
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h k hk) 2
      rw [Real.sq_sqrt ENNReal.toReal_nonneg, add_sq, Real.sq_sqrt h0] at h1
      have h2 : 2 * √((b k).toReal + e) * x ≤ t * ((b k).toReal + e) + 1 / t * x ^ 2 := by
        have := sq_nonneg (t * √((b k).toReal + e) - x)
        rw [sub_sq, mul_pow, Real.sq_sqrt h0] at this
        refine le_of_mul_le_mul_left ?_ ht
        field_simp
        linarith
      rw [← ENNReal.ofReal_toReal (fin (ha k)), ← ENNReal.ofReal_toReal (fin (hb k)), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have := (mean_mono μ step).trans_eq ((mean_add ..).trans (congrArg₂ (· + ·) (mean_mul ..) (mean_const ..)))
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin (avg_le_one μ hb)),
      ENNReal.ofReal_ne_top⟩) this
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin (avg_le_one μ hb))) ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at this
    exact this.trans_eq (by ring)
  have h0 : 0 ≤ (avg μ b).toReal + e := add_nonneg ENNReal.toReal_nonneg he
  unfold Near
  generalize (avg μ a).toReal = p, (avg μ b).toReal + e = y at line h0 ⊢
  refine Real.sqrt_le_iff.2 ⟨by positivity, le_of_forall_pos_le_add fun δ hδ => ?_⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ y = s ^ 2 := ⟨√y, Real.sqrt_nonneg _, (Real.sq_sqrt h0).symm⟩
  rw [Real.sqrt_sq hs]
  obtain ⟨η, hη, h1⟩ : ∃ η, 0 < η ∧ η * (s + x) ≤ δ := ⟨δ / (s + x + 1), by positivity, by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩
  refine (line ((x + η) / (s + η)) (by positivity)).trans ?_
  have e1 : (x + η) / (s + η) * s ^ 2 ≤ (x + η) * s := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg (mul_nonneg (add_nonneg hx hη.le) hs) hη.le]
  have e2 : 1 / ((x + η) / (s + η)) * x ^ 2 ≤ (s + η) * x := by
    rw [one_div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (add_nonneg hs hη.le) hx) hη.le]
  nlinarith
theorem of_ofReal {x : Closed Bool} {y : ℝ≥0∞} (h : ENNReal.ofReal (odds x) = y) : odds x = y.toReal := by
  rw [← h, odds, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
end Moulin.Engine.Maj.Com
