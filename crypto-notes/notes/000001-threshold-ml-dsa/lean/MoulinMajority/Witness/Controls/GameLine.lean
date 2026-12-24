import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Proof.Packed.Base
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof

def lineOf {ι : Type} (x : ι → ℕ) (i : ι) (e : Vals) : ι → Vals := fun j => ((x j : Twin) * (x i : Twin)⁻¹) • e

theorem curve_one (c : ℕ → Vals) (y : ℕ) : curve 1 c y = c 0 + (y : Twin) • c 1 := by
  simp [curve, Finset.sum_range_succ]

theorem line_zero {ι : Type} (x : ι → ℕ) (i a b : ι) (hu : IsUnit ((x a : Twin) - x b)) (e : Vals) (c : ℕ → Vals)
    (h1 : lineOf x i e a = curve 1 c (x a)) (h2 : lineOf x i e b = curve 1 c (x b)) : c 0 = 0 := by
  rw [curve_one] at h1 h2
  simp only [lineOf] at h1 h2
  have h3 : ((x a : Twin) - x b) • c 1 = ((x a : Twin) - x b) • ((x i : Twin)⁻¹ • e) := by
    rw [sub_smul, sub_smul, ← mul_smul, ← mul_smul, mul_comm _ (x i : Twin)⁻¹, mul_comm _ (x i : Twin)⁻¹, mul_smul,
      mul_smul]
    have : (x a : Twin) • c 1 - (x b : Twin) • c 1 = (c 0 + (x a : Twin) • c 1) - (c 0 + (x b : Twin) • c 1) := by abel
    rw [this, ← h1, ← h2, ← mul_smul, ← mul_smul, mul_comm (x i : Twin)⁻¹, mul_comm (x i : Twin)⁻¹]
  rw [hu.smul_left_cancel] at h3
  rw [h3, ← mul_smul] at h1
  exact add_eq_right.1 h1.symm

end MoulinMajority.Ablation.Game
