import MoulinMajority.Live.Hints.Statement
import MoulinHelped.Live.Hints.Proof.Down
import MoulinHelped.Live.Hints.Proof.FewEmpty
import MoulinHelped.Live.Hints.Proof.LinkedMost
import MoulinHelped.Live.Hints.Proof.ReachOf
import MoulinHelped.Live.Hints.Proof.VoidFew
/-! # The game side, and the claims from majority Moulin's chance of one attempt -/
namespace MoulinHelped.Live.Hints
theorem opensWith : OpensWith := opensWith_of fewEmpty completesFew linkedMost
theorem reachesWith : ReachesWith := reachesWith_of fewEmpty completesFew linkedMost
theorem oneChance_of (h : MoulinMajority.Live.Hints.OneChance) : OneChance := failsFit_down h
theorem exp_fig : Real.exp (-15.9) ≤ 1 / 2 ^ 22 := by
  have h := Real.log_two_lt_d9
  rw [one_div, ← Real.exp_log (show (0 : ℝ) < 2 ^ 22 by positivity), ← Real.exp_neg, Real.log_pow]
  exact Real.exp_le_exp.2 (by push_cast; linarith)
theorem figure : Figure := fun G hs hn => by
  have := figureWith G (2 ^ 10) (1 / 2 ^ 16) (1.001 / 2 ^ 20) 15.9 hs hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e := exp_fig
  refine le_trans (le_of_eq (by norm_num)) (this.trans ?_)
  norm_num at e ⊢; linarith
theorem opens_of_chance (h : OneChance) : Opens := fun G c a s m l f n k o ok room ch ne big =>
  opensWith G c a s m l f n k _ _ o ok room ch ne big (by norm_num) (by norm_num) h
theorem reaches_of_chance (h : OneChance) : Reaches := fun G c a s m l f n k o i ok room ch ne big =>
  reachesWith G c a s m l f n k _ _ o i ok room ch ne big (by norm_num) (by norm_num) h
theorem atCaps_of_chance (h : OneChance) : AtCaps := by
  have e := exp_fig
  have := reachesAt_of reachesWith (k := 1024) (p := 1 / 2 ^ 16) (x := 15.9) (η := 1 / 2 ^ 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h (by norm_num at e ⊢; linarith)
  rwa [show 1024 * 1024 = 2 ^ 20 from rfl] at this
end MoulinHelped.Live.Hints
