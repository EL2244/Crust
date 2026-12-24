import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Majority.Field
noncomputable section
namespace MoulinUnaided.Whole.KeyStore.Chain
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg Near)

theorem near_between {a a' b b' x e c d : ℝ} (h : Near a' b' x e) (ha : a ≤ a' + c) (hb : b' ≤ b + d) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (h0 : 0 ≤ a') (h1 : 0 ≤ b' + e) : Near a b x (e + c + d) := by
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt h0, add_sq, Real.sq_sqrt h1] at h2
  have h3 : √(b' + e) ≤ √(b + (e + c + d)) := Real.sqrt_le_sqrt (by linarith)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h3 hx]
theorem real_le {a b : ℝ≥0∞} {c : ℝ} (hb : b ≤ 1) (hc : 0 ≤ c) (h : a ≤ b + .ofReal c) : a.toReal ≤ b.toReal + c := by
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) h).trans_eq ?_
  rw [ENNReal.toReal_add fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc]
end MoulinUnaided.Whole.KeyStore.Chain
