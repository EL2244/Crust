import Freshet.Witness.Rows
import ShortLived.Proof.Rows
/-! # The rows of Freshet meet the premises of the one-signer bound -/
noncomputable section
namespace Freshet.Rows
open Common ShortLived ShortLived.Draw ShortLived.Rows

/-- The tests on integers that each row passes: the weights' shapes, the body's bits, and the posterior widths 26 and
7.5 by the integer test of `post_ge`. -/
theorem rows_ok : ∀ w ∈ rows, Ok w.s1 w.s2 w.y1 w.y2 w.b w.B ∧ w.L ≤ 2 ^ 20 ∧
    25 * 26 ^ 2 * (4096 * norm2 w.y1 + w.B * (4096 * norm2 w.s1)) + 100 * 1 ^ 2 * (4096 * norm2 w.s1) ≤
      1 ^ 2 * (4096 * norm2 w.s1) * (4096 * norm2 w.y1) + 2500 * 26 ^ 2 ∧
    25 * 15 ^ 2 * (4096 * norm2 w.y2 + w.B * (4096 * norm2 w.s2)) + 100 * 2 ^ 2 * (4096 * norm2 w.s2) ≤
      2 ^ 2 * (4096 * norm2 w.s2) * (4096 * norm2 w.y2) + 2500 * 15 ^ 2 := by decide +kernel

theorem rowsFit_core : RowsFit := by
  intro w hw
  obtain ⟨ok, hc, t1, t2⟩ := rows_ok w hw
  have p1 := post_ge (norm2_pos ok.1) (norm2_pos ok.2.2.1) one_pos t1
  have p2 := post_ge (norm2_pos ok.2.1) (norm2_pos ok.2.2.2.1) two_pos t2
  have q1 : 26 ≤ Widths.post w.B (spread w.s1) (spread w.y1) := le_trans (by norm_num) p1
  have q2 : 7.5 ≤ Widths.post w.B (spread w.s2) (spread w.y2) := le_trans (by norm_num) p2
  have hf := factors w.signer w.widths hc q1 q2
  exact ⟨fit_of ok w.L 0 (by linarith) (by linarith), q1, q2, hf.1, hf.2⟩
end Freshet.Rows
