import MoulinTracked.Proof.Lines35.Data
import Moulin.Proof.Renyi.HClose2

open Finset

namespace MoulinTracked.Proof.Lines35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs

lemma rc {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h
lemma rcl {a b : ℚ} (h : a < b) : (a : ℝ) < b := by exact_mod_cast h

lemma exp_tay4 {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ (tay4 x : ℝ) := by
  have h0' : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have he := H2.Cl.exp_le (x := (x : ℝ)) (by rw [abs_of_nonneg h0']; exact_mod_cast h1)
  rw [abs_of_nonneg h0'] at he
  unfold tay4; push_cast; exact he

end MoulinTracked.Proof.Lines35
