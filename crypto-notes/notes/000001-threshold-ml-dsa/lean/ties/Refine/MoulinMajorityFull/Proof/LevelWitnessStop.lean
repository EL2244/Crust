import Refine.MoulinMajorityFull.Proof.LevelWitness
open Moulin MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
namespace Numbers
theorem looks_wide {M n : ℕ} (hM : M ≤ 2 ^ 73) (hn : n < 2 ^ 60) : (looksAt (2 ^ 35) (33 * 2 ^ 35) M n : ℝ) ≤ 17 * 2 ^ 236 := by
  have a : 33 * 2 ^ 35 * (n + 1) ^ 2 ≤ 33 * 2 ^ 35 * (2 ^ 60) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)
  have b : looksAt (2 ^ 35) (33 * 2 ^ 35) M n ≤ (2 ^ 41 + 2 ^ 6 + 33 * 2 ^ 35 * (2 ^ 60) ^ 2) * (128 * (2 ^ 73 + 2) + 2) +
      2 * (33 * 2 ^ 35 * (2 ^ 60) ^ 2 * (2 ^ 73 + 2)) :=
    Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_left a _) (by omega))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_trans (max_le (Nat.le_trans (by norm_num) (Nat.le_mul_of_pos_right _ (by positivity))) le_rfl) a) (by omega)))
  exact_mod_cast b.trans (by norm_num)
variable {q' d h M n : ℕ}
set_option exponentiation.threshold 600 in
theorem mixed_le (hq : q' ≤ 2 ^ 180) (hd : d ≤ 2 ^ 32) (hh : h ≤ 2 ^ 180) (L s t C : ℝ) (m : (looksAt (2 ^ 35) (33 * 2 ^ 35) M n : ℝ) ≤ L)
    (s0 : 0 ≤ s) (t0 : 0 ≤ t) (C0 : 0 ≤ C) (a : (L + 2 ^ 181) * (5 * (1 / 2 ^ 256)) ≤ s ^ 2) (b : 6 * (L + 2 ^ 181) ≤ t ^ 2)
    (c : (3 * 2 ^ 180 + (L + 2 ^ 181)) * (1 / 2 ^ 512) ≤ C) :
    stopAt (Mix.mixed q' d h) M n ≤ (s + 2 * (13 / 2 ^ 24)) ^ 2 + (8 * (17 / 4 * 2 ^ 106) + t) ^ 2 * C := by
  have q1 : (q' : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
  have d1 : (d : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hd
  have h1 : (h : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hh
  have dq : (d : ℝ) * q' ≤ 2 ^ 32 * 2 ^ 180 := mul_le_mul d1 q1 (Nat.cast_nonneg _) (by norm_num)
  generalize e : looksAt (2 ^ 35) (33 * 2 ^ 35) M n = l at m
  have u : (l : ℝ) + 2 * h ≤ L + 2 ^ 181 := by linarith
  have A := qsearch_le q' d h l _ _ s (13 / 2 ^ 24) mu_nonneg mu_le s0 (by norm_num)
    ((mul_le_mul_of_nonneg_right u (by norm_num)).trans a) (by linarith)
  have B := qcollide_le q' d h l (1 / 2 ^ 512) (17 / 4 * 2 ^ 106) t C (by norm_num) (by norm_num) t0 (by linarith) (by linarith)
    ((mul_le_mul_of_nonneg_right (by linarith) (by norm_num)).trans c)
  rw [stopAt, stopBound, e]
  exact add_le_add (max_le (sq_nonneg _) A) (max_le (mul_nonneg (sq_nonneg _) C0) B)
set_option exponentiation.threshold 600 in
theorem counted_from (hh : h ≤ 2 ^ 180) (L : ℝ) (m : (looksAt (2 ^ 35) (33 * 2 ^ 35) M n : ℝ) ≤ L) :
    stopAt (Gains.counted h) M n ≤ (2 ^ 181 + L) * (5 * (1 / 2 ^ 256)) + (2 ^ 181 + L) * (2 ^ 181 + L) * (1 / 2 ^ 512) := by
  have h1 : (h : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hh
  generalize e : looksAt (2 ^ 35) (33 * 2 ^ 35) M n = l at m
  have u : 2 * (h : ℝ) + l ≤ 2 ^ 181 + L := by linarith
  have z : 0 ≤ 2 * (h : ℝ) + l := add_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have A := csearch_le h l _ _ _ mu_nonneg mu_le (mul_le_mul_of_nonneg_right u (by norm_num))
  have C := ccollide_le h l (1 / 2 ^ 512) _ (by norm_num) (mul_le_mul_of_nonneg_right (mul_le_mul u u z (z.trans u)) (by norm_num))
  rw [stopAt, stopBound, e]
  exact add_le_add (max_le (mul_nonneg (z.trans u) (by norm_num)) A) (max_le (mul_nonneg (mul_self_nonneg _) (by norm_num)) C)
theorem figure_le {q d h R q₁ d₁ h₁ R₁ : ℝ} (a : d * q ≤ d₁ * q₁) (b : h ≤ h₁) (c : R ≤ R₁) : bound q d h R 0 0 0 ≤ bound q₁ d₁ h₁ R₁ 0 0 0 := by
  unfold bound
  generalize ex : (1 : ℝ) / 2 ^ 1000 + 1.02 * (1.04 * (0 + 1 / 2 ^ 4900 : ℝ) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) = x
  have two (k : ℕ) : (0 : ℝ) ≤ 1 / 2 ^ k := one_div_nonneg.2 (pow_nonneg two_pos.le k)
  have x0 : 0 ≤ x := ex ▸ add_nonneg (two _) (mul_nonneg (by norm_num) (_root_.Real.rpow_nonneg (add_nonneg (mul_nonneg (by norm_num)
    (_root_.Real.rpow_nonneg (by rw [zero_add]; exact two _) _)) (two _)) _))
  have r := mul_le_mul_of_nonneg_right c x0
  refine pow_le_pow_left₀ (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (_root_.Real.sqrt_nonneg _)) (two _)) (_root_.Real.sqrt_nonneg _))
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (_root_.Real.sqrt_le_sqrt (by linarith)) (by norm_num)) le_rfl)
      (_root_.Real.sqrt_le_sqrt (by linarith))) 2
theorem mu_ge : 2 / 2 ^ 255 ≤ spentChance Moulin.P + spentChance q + ballChance + auditChance + 2 / 2 ^ 255 :=
  le_add_of_nonneg_left (add_nonneg (add_nonneg (add_nonneg (spentChance_nonneg Moulin.P) (spentChance_nonneg q)) ballChance_nonneg) auditChance_nonneg)
end Numbers
open Refine.MoulinMajorityFull.Level.Numbers
set_option exponentiation.threshold 600 in
theorem stopCapped : StopCapped := fun q d h M n hq hd hh hM => by
  refine ⟨fun hn => ?_, fun hn => ⟨?_, (counted_from hh _ (looks_wide hM hn)).trans (by norm_num)⟩⟩
  · have a := (mixed_le hq hd hh _ (9 / 2 ^ 39) (5 * 2 ^ 90) (1 / 2 ^ 329) (looks_le hM hn) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).trans (show _ ≤ (1 : ℝ) / 2 ^ 38 by norm_num)
    refine ⟨a, (counted_from hh _ (looks_le hM hn)).trans (by norm_num), fun R hR => ?_⟩
    have f := (Numbers.figure_le (q := q) (d := d) (h := h) (R := R) (mul_le_mul (by exact_mod_cast hd) (by exact_mod_cast hq) (Nat.cast_nonneg _) (by norm_num))
      (by exact_mod_cast hh) (by exact_mod_cast hR)).trans printed.1
    linarith
  · exact (mixed_le hq hd hh _ (10 / 2 ^ 10) (11 * 2 ^ 118) (18 / 2 ^ 276) (looks_wide hM hn) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
theorem stopPasses : StopPasses := fun q' d h M n => by
  have g := mu_ge
  unfold stopAt stopBound
  generalize looksAt (2 ^ 35) (33 * 2 ^ 35) M n = l
  generalize spentChance Moulin.P + spentChance q + ballChance + auditChance + 2 / 2 ^ 255 = μ at g
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have m0 : (0 : ℝ) ≤ 2 / 2 ^ 255 := by norm_num
  refine ⟨fun u => le_add_of_le_of_nonneg (le_max_of_le_right ?_) (le_max_left ..), fun u => le_add_of_le_of_nonneg (le_max_of_le_right ?_) (le_max_left ..)⟩
  · simp only [Mix.mixed, Gains.quantum]
    push_cast
    refine one_le_pow₀ ?_
    have a := _root_.Real.sqrt_nonneg (((l : ℝ) + 2 * h) * μ)
    have b := _root_.Real.sqrt_nonneg (2 * (d : ℝ) * q' * μ)
    rcases u with u | u
    · have u : (2 : ℝ) ^ 251 ≤ d * q' := by exact_mod_cast u
      have := mul_le_mul u g m0 (le_trans (by norm_num) u)
      have : 1 / 2 ≤ √(2 * (d : ℝ) * q' * μ) := _root_.Real.le_sqrt_of_sq_le (by linarith)
      linarith
    · have u : (2 : ℝ) ^ 253 ≤ h := by exact_mod_cast u
      have := mul_le_mul (show (2 : ℝ) ^ 254 ≤ l + 2 * h by linarith) g m0 (by linarith)
      have : 1 ≤ √(((l : ℝ) + 2 * h) * μ) := _root_.Real.le_sqrt_of_sq_le (by linarith)
      linarith
  · simp only [Gains.counted]
    push_cast
    have u : (2 : ℝ) ^ 253 ≤ h := by exact_mod_cast u
    have := mul_le_mul (show (2 : ℝ) ^ 254 ≤ 2 * h + l by linarith) g m0 (by linarith)
    linarith
end Refine.MoulinMajorityFull.Level
