import HelpedWhiteout.Proof.RoundedTests
import HelpedWhiteout.Proof.RoundedCert
import HelpedWhiteout.Proof.RowsFit
/-! # The row on rung 3 meets the premises -/
noncomputable section
namespace HelpedWhiteout.Rounded
open Common Finset ShortLived.Draw

theorem sq_one : spread [1] ^ 2 = 4096 / 25 := by rw [spread_sq]; norm_num [norm2]
theorem evens : Flurry.Pool.Evens (1 / 2 ^ 220) 7309 1116 := by
  simpa only [Rat.cast_ofNat] using Rows.evens_of (by norm_num) (by norm_num) cert
theorem rowFits : RowFits := by
  refine ⟨fun N T f m most C pick h1 h2 h3 h4 h5 => ?_, budgets⟩
  obtain ⟨⟨g1, g2, b, w1, w2⟩, ⟨t1, t2⟩, e1, e2⟩ := ok h4 h5
  have p : 0 < spread [1, 5] := lt_of_lt_of_le two_pos (spread_ge (by decide))
  have p' : 0 < spread [1] := lt_of_lt_of_le two_pos (spread_ge (by decide))
  refine ⟨⟨⟨h1, h2, show N < 2 ^ 20 - 3 by omega⟩, ⟨b, le_trans (by norm_num) (Flurry.Rows.wide w1), by positivity⟩,
    pair_ratio (l := [1, 5]) (l' := [1]) (by decide) (by decide), ?_⟩,
    ⟨⟨lt_of_lt_of_le (by norm_num) (Flurry.Rows.wide w1), lt_of_lt_of_le (by norm_num) (Flurry.Rows.wide w2)⟩,
      ⟨by norm_num, by norm_num, p, p'⟩, ⟨?_, ?_⟩, ?_, ?_⟩,
    by positivity, 7309, 1116, evens, by norm_num, by norm_num, Rows.room e1, Rows.room e2⟩
  · rw [show (setting N T f m most C pick).piece = pair (first m) (second m) from Rows.draw_law (first m) (second m)]
    exact pair_ratio g1 g2
  · show 4 ≤ spread [1, 5] ^ 2 - 8.48 ^ 2
    rw [Rows.sq_key]; norm_num
  · show 4 ≤ spread [1] ^ 2 - 1.299 ^ 2
    rw [sq_one]; norm_num
  · show _ < 1 / 8.48 ^ 2 - 1 / spread [1, 5] ^ 2
    rw [Rows.sq_key]; exact (Flurry.Rows.div_lt w1 (by norm_num) t1).trans_eq (by norm_num)
  · show _ < 1 / 1.299 ^ 2 - 1 / spread [1] ^ 2
    rw [sq_one]; exact (Flurry.Rows.div_lt w2 (by norm_num) t2).trans_eq (by norm_num)
end HelpedWhiteout.Rounded
