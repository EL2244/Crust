import Ml87.Pingo.Proof.Base.Scores.Rounding
import Ml87.Pingo.Statement.Base.Relation
-- A copy of `Pingo.Squares.Proof.Meets`, cut to what is used here.
/-! # A bound on `Bt` from the deviation of a row -/
noncomputable section
namespace Pingo.Squares
open Finset Coin Relation

theorem bt_le {r : Row} (h : dev r ≤ 0.17) : r.Bt ≤ 1028700 := by
  have hd := Scores.Proof.delta_mem
  have e : dev r = r.Bt * delta / 2 ^ 14 := by unfold dev varpi; field_simp
  rw [e] at h
  have : (r.Bt : ℝ) ≤ 1028700 := by
    by_contra h1
    nlinarith [not_le.1 h1, hd.1]
  exact_mod_cast this


end Pingo.Squares
