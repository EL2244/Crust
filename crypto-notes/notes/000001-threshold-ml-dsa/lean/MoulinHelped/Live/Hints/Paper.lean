import MoulinHelped.Live.Hints.Main
/-! # The figure at the rate that is proved on paper

Corollary 3 of proofs/moulin-majority-progress.md proves `FailsFit` at 0.918 and 2^-40 on paper. With this premise the network signs within 128 batches but for 2^-12.
The limits are those of `Statement`. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live.Hints
open Finset
set_option exponentiation.threshold 400

/-- Under the premise, the network of either kind reaches a signature in 128 batches but for 2^-12, in one setup at 9 of 25 parties with 8 corrupt, who are left out of the batches. -/
def AtPaperRate : Prop := FailsFit (.ofReal 0.918) (.ofReal (1 / 2 ^ 40)) → ReachesAt 128 (1 / 2 ^ 12)

theorem failure_128 (G : Setup) (hs : Clean.Sizes G G.maxRuns) (hn : G.n = 25) : failure G 128 1 0.918 (1 / 2 ^ 40) ≤ 1 / 2 ^ 12 := by
  have r := ratio_le hs.1 hs.2.1
  have mk : (G.maxKeys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hs.1
  have c : checkError G ≤ 2 ^ 90 / 2 ^ 329 + 2 ^ 90 / 2 ^ 169 := by
    have : (G.maxRuns : ℝ) ≤ 2 ^ 90 := by exact_mod_cast hs.2.2.2
    unfold checkError; gcongr
  have w : (2 ^ 22 : ℝ) ≤ 2 ^ (22.88 : ℝ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have v : (128 : ℝ) / (2 * 2 ^ (22.88 : ℝ)) ≤ 128 / (2 * 2 ^ 22) := by gcongr
  have j : (G.maxKeys : ℝ) / 2 ^ 146 ≤ 2 ^ 23 / 2 ^ 146 := by gcongr
  have pw : (0.918 + (2 ^ 24 * (25 + 1) ^ 2 * (256 + 128 ^ 2) + 1) / 2 ^ 368 : ℝ) ^ 127 ≤ 0.00002 :=
    (pow_le_pow_left₀ (by positivity) (by norm_num : _ ≤ (0.9181 : ℝ)) _).trans (by norm_num)
  have top := mul_le_mul r (show (0.918 + (2 ^ 24 * (25 + 1) ^ 2 * (256 + 128 ^ 2) + 1) / 2 ^ 368 : ℝ) ^ 127 + (256 + 128) * 25 / 2 ^ 82 +
    256 * (1 / 2 ^ 40 + 1 / 2 ^ 198 + 2 ^ 24 * (25 + 1) ^ 2 * (256 + 128 ^ 2) / 2 ^ 241) + 1 / 2 ^ 14 ≤ 0.000082 from
      le_trans (add_le_add (add_le_add (add_le_add pw le_rfl) le_rfl) le_rfl) (by norm_num)) (by positivity) (by norm_num)
  unfold failure
  simp only [hn, Nat.cast_ofNat, Nat.cast_one, one_add_one_eq_two, Nat.add_one_sub_one]
  refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add top v) le_rfl) le_rfl) (mul_le_mul_of_nonneg_left c (by norm_num))) j) ?_
  norm_num

theorem Main.reaches_at_paper_rate : AtPaperRate := fun fit => by
  obtain ⟨G, ok, room, ch, sz, hn, all, t, f, eight⟩ := Main.room_for_many
  refine ⟨G, ok, sz, all, t, f, eight, fun K big z m fast o₀ i => ?_⟩
  have a := Main.reaches_with G 0 K z m G.corrupt fast 128 1 0.918 (1 / 2 ^ 40) o₀ i ok (room _ (by norm_num)) ch (card_pos.1 (by omega)) big
    (by norm_num) (by norm_num) fit
  exact le_trans (by linarith [failure_128 G sz hn]) a
end MoulinHelped.Live.Hints
