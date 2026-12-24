import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Majority.Field
noncomputable section
namespace MoulinUnaided.Whole.KeyStore.Fourth
open Classical Finset
open scoped ENNReal
open Common (avg Near)

theorem near_le {a b x e c : ℝ} (h : Near a b x e) (hb : b ≤ c) (s : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c + e) (hx : 0 ≤ x) :
    a + s ≤ (√(c + s + e) + x) ^ 2 := by
  have h1 : a ≤ (√(c + e) + x) ^ 2 :=
    (Real.sqrt_le_iff.1 (le_trans h (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl))).2
  have h2 : √(c + e) ≤ √(c + s + e) := Real.sqrt_le_sqrt (by linarith)
  have h3 := Real.sq_sqrt hc
  have h4 := Real.sq_sqrt (show 0 ≤ c + s + e by linarith)
  nlinarith [Real.sqrt_nonneg (c + e)]
end MoulinUnaided.Whole.KeyStore.Fourth
