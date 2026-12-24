import Glaze.Game.Quantum.Statement.Whole
/-! # The terms of pool, sessions and seeds in numbers -/
noncomputable section
namespace Glaze.Game.Quantum.Whole
open Common _root_.Quantum Real

set_option exponentiation.threshold 600 in
theorem layerSizes : LayerSizes := by
  intro n q hq d hd h hh M hM N hN m hm Qr hr ha R1 R2 v n'
  have root {x b : ℝ} (hb : 0 ≤ b) (h : x ≤ b ^ 2) : √x ≤ b := sqrt_le_iff.2 ⟨hb, h⟩
  have q' : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have d' : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hd
  have h' : (h : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hh
  have r' : (Qr : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hr
  have a' : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  have N' : (N : ℝ) ≤ 20 := by exact_mod_cast hN
  have M' : ((2 ^ 5 * M : ℕ) : ℝ) ≤ 2 ^ 77 := by exact_mod_cast (show 2 ^ 5 * M ≤ 2 ^ 77 by omega)
  have m' : (m.choose 2 : ℝ) ≤ 21 := by exact_mod_cast (Nat.choose_le_choose 2 hm).trans (by decide)
  have P' : (N.choose 2 : ℝ) ≤ 190 := by exact_mod_cast (Nat.choose_le_choose 2 hN).trans (by decide)
  have c' : (poolReads (h + 2 ^ 21 * M) (2 ^ 5 * M) : ℝ) ≤ 2 ^ 103 := by
    exact_mod_cast (show poolReads (h + 2 ^ 21 * M) (2 ^ 5 * M) ≤ 2 ^ 103 by unfold poolReads; omega)
  have o' : (own n' : ℝ) ≤ 2 ^ 97 := by exact_mod_cast (show own n' ≤ 2 ^ 97 by simp only [own, n', lowered]; omega)
  have w' : ((own n' + 1 * (2 ^ 17 * (2 ^ 5 * M + 1)) : ℕ) : ℝ) ≤ 2 ^ 97 := by
    exact_mod_cast (show own n' + 1 * (2 ^ 17 * (2 ^ 5 * M + 1)) ≤ 2 ^ 97 by simp only [own, n', lowered]; omega)
  have dq : (d : ℝ) * q ≤ 2 ^ 192 := (mul_le_mul d' q' (by positivity) (by positivity)).trans (by norm_num)
  clear hq hd hh hr ha
  constructor
  · have z₂ : 0 ≤ rootTerm n' v m := add_nonneg (mul_nonneg zero_le_two (sqrt_nonneg _)) (mul_nonneg zero_le_two (sqrt_nonneg _))
    have a₁ : poolRoot q d (h + 2 ^ 21 * M) (2 ^ 5 * M) N Qr ≤ 2 * √(2 ^ 192 * 190 / 2 ^ 256) + 2 * √(2 ^ 192 / 2 ^ 256) +
        8 * (2 ^ 128 + 2 ^ 103) * √(2 ^ 6 * (2 ^ 77 + 1) / 2 ^ 512) + √((2 ^ 128 + 2 ^ 103) * (2 * 2 ^ 64) / 2 ^ 256) +
        2 * √(2 ^ 192 * (2 * 2 ^ 64) / 2 ^ 512) := by
      unfold poolRoot; dsimp only; gcongr
    have a₂ : rootTerm n' v m ≤ 2 * √(2 ^ 192 * (21 / 2 ^ 256)) + 2 * √(2 ^ 192 * (1 / 2 ^ 256)) := by
      simp only [rootTerm, v, lowGains, overCheck, Gains.under, sharp, Gains.quantum, max_self, Nat.cast_one, one_mul]
      gcongr
    have a₃ : seedRoot q d 256 ≤ 2 * √(2 ^ 192 * 256 / 2 ^ 256) := by unfold seedRoot; push_cast; gcongr
    have b₁ := root (x := 2 ^ 192 * 190 / 2 ^ 256) (b := 13.8 / 2 ^ 32) (by positivity) (by norm_num)
    have b₂ := root (x := 2 ^ 192 / 2 ^ 256) (b := 1 / 2 ^ 32) (by positivity) (by norm_num)
    have b₃ := root (x := 2 ^ 6 * (2 ^ 77 + 1) / 2 ^ 512) (b := 1 / 2 ^ 200) (by positivity) (by norm_num)
    have b₄ := root (x := (2 ^ 128 + 2 ^ 103) * (2 * 2 ^ 64) / 2 ^ 256) (b := 1.5 / 2 ^ 32) (by positivity) (by norm_num)
    have b₅ := root (x := 2 ^ 192 * (2 * 2 ^ 64) / 2 ^ 512) (b := 1 / 2 ^ 40) (by positivity) (by norm_num)
    have b₆ := root (x := 2 ^ 192 * (21 / 2 ^ 256)) (b := 4.6 / 2 ^ 32) (by positivity) (by norm_num)
    have b₇ := root (x := 2 ^ 192 * (1 / 2 ^ 256)) (b := 1 / 2 ^ 32) (by positivity) (by norm_num)
    have b₈ := root (x := 2 ^ 192 * 256 / 2 ^ 256) (b := 16 / 2 ^ 32) (by positivity) (by norm_num)
    have z₁ : 0 ≤ poolRoot q d (h + 2 ^ 21 * M) (2 ^ 5 * M) N Qr := by unfold poolRoot; generalize poolReads _ _ = c; positivity
    have z₃ : 0 ≤ seedRoot q d 256 := by unfold seedRoot; positivity
    have two : (2 : ℝ) ^ (51.5 : ℝ) ≤ 2 ^ 51 * 1.415 := by
      rw [show (51.5 : ℝ) = (51 : ℕ) + 1 / 2 by norm_num, rpow_add two_pos, rpow_natCast, ← sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left (root (by norm_num) (by norm_num)) (by positivity)
    refine le_trans (pow_le_pow_left₀ (by positivity) (show _ ≤ (75 : ℝ) / 2 ^ 32 by linarith) 2)
      (le_trans (by norm_num) (one_div_le_one_div_of_le (by positivity) two))
  · have a₁ : poolPlain q (h + 2 ^ 21 * M) (2 ^ 5 * M) N Qr ≤ (2 ^ 103 * (190 + 2) + 20 ^ 4 + (2 ^ 128 + 2 ^ 103) * (2 * 2 ^ 64)) / 2 ^ 256 +
        (72 * (2 ^ 128 + 2 ^ 103) ^ 3 + (2 ^ 103 + 2 * 2 ^ 64) * (2 * 2 ^ 64)) / 2 ^ 512 := by
      unfold poolPlain; generalize poolReads _ _ = c at c' ⊢; dsimp only; gcongr
    have col : v.collide 1 (own n') (1 / 2 ^ 512) ≤ (2 * 2 ^ 97 + (2 ^ 97 + 2 ^ 103)) ^ 2 * ((2 ^ 128 + (2 ^ 97 + 2 ^ 103)) * (1 / 2 ^ 512)) := by
      refine ((min_le_left ..).trans (min_le_right ..)).trans ?_
      simp only [collisionBound, max_self, Nat.cast_one, show max ((2 : ℝ) * 1 - 1) 0 = 1 by norm_num, one_mul] at w' ⊢
      generalize poolReads _ _ = c at c' ⊢; generalize own n' + _ = w at w' ⊢
      have : √(2 * (d : ℝ) * q) ≤ 2 ^ 97 := root (by positivity) (by linarith only [dq])
      gcongr
    have pi : π ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2
    have a₂ : plainTerm n' v m ≤ (2 ^ 97 + 2 ^ 103) * (21 / 2 ^ 256) + 21 ^ 2 / 2 ^ 257 + (2 ^ 97 + 2 ^ 103) * (1 / 2 ^ 256) +
        3.15 ^ 2 * (2 * 2 ^ 128 + (2 ^ 97 + 2 ^ 103)) ^ 3 / (3 * 2 ^ 512) +
        (2 * 2 ^ 97 + (2 ^ 97 + 2 ^ 103)) ^ 2 * ((2 ^ 128 + (2 ^ 97 + 2 ^ 103)) * (1 / 2 ^ 512)) + 2 ^ 97 / 2 ^ 512 := by
      unfold plainTerm
      refine le_trans (add_le_add_left (add_le_add_right col _) _) ?_
      simp only [v, lowGains, overCheck, Gains.under, sharp, Gains.quantum, max_self, Nat.cast_one, one_mul, mul_one] at w' ⊢
      generalize poolReads _ _ = c at c' ⊢; generalize own n' + _ = w at w' ⊢; generalize own n' = o at o' ⊢
      rw [Nat.cast_pow, Nat.cast_ofNat]
      gcongr
    have a₃ : seedPlain n.R h 256 N ≤ (2 ^ 96 + 256 * 2 ^ 22) * 256 / 2 ^ 256 + (2 / 3) ^ 256 := by
      have l : 1 / 3 ≤ 1 / n.R := one_div_le_one_div_of_le (by linarith) R2
      have u : 1 / n.R ≤ 1 := (div_le_one (by linarith)).2 R1
      unfold seedPlain; push_cast
      gcongr
      any_goals omega
      all_goals linarith
    have a₄ : poolLoss { n with q := 2 ^ 25 * (2 ^ 5 * M + 1), qM := 2 ^ 5 * M } Qr N ≤
        12 * (2 ^ 25 * (2 ^ 77 + 1) + 2 ^ 10 * (2 ^ 77 + 32) + 2 ^ 72 * 20 ^ 2) ^ 2 / 2 ^ 513 +
        (3 * 20 + 2 * 190) * (2 ^ 25 * (2 ^ 77 + 1) + 2 ^ 10 * (2 ^ 77 + 32) + 2 ^ 72 * 20 ^ 2) / 2 ^ 256 +
        2 * 2 ^ 64 / (prime : ℝ) ^ 3 + 2 ^ 72 / (prime : ℝ) ^ 4 := by
      have : ((2 ^ 25 * (2 ^ 5 * M + 1) : ℕ) : ℝ) ≤ 2 ^ 25 * (2 ^ 77 + 1) := by
        exact_mod_cast (show 2 ^ 25 * (2 ^ 5 * M + 1) ≤ 2 ^ 25 * (2 ^ 77 + 1) by omega)
      unfold poolLoss; dsimp only; gcongr
    exact (add_le_add (add_le_add (add_le_add a₁ a₂) a₃) a₄).trans (by norm_num [prime])

end Glaze.Game.Quantum.Whole
