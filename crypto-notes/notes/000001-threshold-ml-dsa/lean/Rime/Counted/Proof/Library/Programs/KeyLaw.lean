import Common.Laws
import Rime.Proof.Figures.Defs
noncomputable section
namespace Rime.Counted.Library.Programs.Key
open Classical Finset
open Rime.Constants (coin)

theorem coin_true {p : ℝ} (h : p ≤ 1) : coin p true = .ofReal p := min_eq_left (ENNReal.ofReal_le_one.2 h)
theorem coin_false {p : ℝ} (h0 : 0 ≤ p) (h : p ≤ 1) : coin p false = .ofReal (1 - p) := by
  change 1 - min (ENNReal.ofReal p) 1 = _
  rw [min_eq_left (ENNReal.ofReal_le_one.2 h), ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
theorem bool_ext {l l' : PMF Bool} (h : l true = l' true) : l = l' := by
  have e := l.tsum_coe; have e' := l'.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at e e'
  ext b; cases b
  · exact (ENNReal.add_right_inj (l'.apply_ne_top true)).1 (by rw [e', ← h, e])
  · exact h
end Rime.Counted.Library.Programs.Key
