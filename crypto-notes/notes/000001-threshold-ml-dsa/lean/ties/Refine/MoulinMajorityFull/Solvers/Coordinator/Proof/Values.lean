import Refine.MoulinMajorityFull.Solvers.Coordinator.Statement
import Refine.MoulinMajorityFull.Proof.LevelWitness
/-! # Values of the bound with no lattice term -/
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Blame
open Common Refine.MoulinMajorityFull.Level Refine.MoulinMajorityFull.Level.Numbers

theorem floor_with (G : Setup) (level n M : ℕ) (v : Gains) (q d h : ℕ) (Z : ℝ) (hZ : 0 ≤ Z) :
    1 / 2 ^ 82 + Z + (if level < 2 then (0 : ℝ) else (n : ℝ) / (2 : ℝ) ^ (22.88 : ℝ)) ≤ bound (G := G) level n M v q d h 0 Z := by
  unfold bound OnBytes.bound
  have e0 : (0 : ℝ) ≤ (if level < 2 then (0 : ℝ) else (n : ℝ) / (2 : ℝ) ^ (22.88 : ℝ)) := by split <;> positivity
  generalize (if level < 2 then (0 : ℝ) else (n : ℝ) / (2 : ℝ) ^ (22.88 : ℝ)) = e at e0
  have s0 : 0 ≤ stopBound v (2 ^ 35) (33 * 2 ^ 35) M n := add_nonneg (le_max_left ..) (le_max_left ..)
  generalize stopBound v (2 ^ 35) (33 * 2 ^ 35) M n = s at s0
  have w0 : (0 : ℝ) ≤ 1.001 * (G.maxKeys : ℝ) *
      (1 / 2 ^ 1000 + 1.02 * (1.04 * (0 + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ)) := by positivity
  generalize 1.001 * (G.maxKeys : ℝ) *
    (1 / 2 ^ 1000 + 1.02 * (1.04 * (0 + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ)) = w at w0
  have a0 : (0 : ℝ) ≤ 2.001 * √(d * q / 2 ^ 254) + 1 / 2 ^ 160 := by positivity
  generalize 2.001 * √((d : ℝ) * q / 2 ^ 254) + 1 / 2 ^ 160 = a at a0
  have h0 : (0 : ℝ) ≤ h / 2 ^ 254 := by positivity
  generalize (h : ℝ) / 2 ^ 254 = y at h0
  have c0 : (0 : ℝ) < 1 / 2 ^ 82 := by positivity
  generalize (1 : ℝ) / 2 ^ 82 = c at c0
  have x0 : 0 ≤ Z + y + c + e + w := by positivity
  have := Real.sq_sqrt x0
  have := Real.sqrt_nonneg (Z + y + c + e + w)
  nlinarith
set_option exponentiation.threshold 600 in
/-- The stop at up to 2^128 calls of each kind. -/
theorem stop_small {q d h M n : ℕ} (hq : q ≤ 2 ^ 128) (hd : d ≤ 2 ^ 32) (hh : h ≤ 2 ^ 128) (hM : M ≤ 2 ^ 73) (hn : n < 2 ^ 20) :
    stopAt (Mix.mixed q d h) M n ≤ 1 / 2 ^ 89 := by
  have q1 : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have d1 : (d : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hd
  have h1 : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
  have dq : (d : ℝ) * q ≤ 2 ^ 32 * 2 ^ 128 := mul_le_mul d1 q1 (Nat.cast_nonneg _) (by norm_num)
  have m := looks_le hM hn
  generalize e : looksAt (2 ^ 35) (33 * 2 ^ 35) M n = l at m
  have A := qsearch_le q d h l _ _ (13 / 2 ^ 50) (13 / 2 ^ 50) mu_nonneg mu_le (by positivity) (by positivity)
    ((mul_le_mul_of_nonneg_right (show _ ≤ (2 : ℝ) ^ 161 + 2 * 2 ^ 128 by linarith) (by positivity)).trans (by norm_num)) (by linarith)
  have C := qcollide_le q d h l (1 / 2 ^ 512) (17 / 4 * 2 ^ 80) (2 ^ 82) (1 / 2 ^ 350) (by positivity) (by positivity) (by positivity)
    (by linarith) (by linarith)
    ((mul_le_mul_of_nonneg_right (show _ ≤ (2 : ℝ) ^ 162 by linarith) (by positivity)).trans (by norm_num))
  rw [stopAt, stopBound, e]
  exact (add_le_add (max_le (by positivity) A) (max_le (by positivity) C)).trans (by norm_num)
set_option exponentiation.threshold 6000 in
theorem zero : (1.04 * ((0 : ℝ) + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) ≤ 2 * 1.001 / 2 ^ 134 :=
  inner_le (Y := 0) (c := 1) (c' := 1.001) (i := 500) (j := 134) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
set_option exponentiation.threshold 1100 in
theorem values : Values where
  floor G level n M v q d h Z hZ := le_trans (le_add_of_nonneg_right (by split <;> positivity)) (floor_with G level n M v q d h Z hZ)
  void G n M v q d h Z hZ hn := by
    refine le_trans ?_ (floor_with G 2 n M v q d h Z hZ)
    rw [if_neg (by norm_num)]
    have a : (2 : ℝ) ^ (22.88 : ℝ) ≤ 2 ^ (23 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have b : (2 : ℝ) ^ (23 : ℝ) ≤ n := by rw [show (23 : ℝ) = (23 : ℕ) by norm_num, Real.rpow_natCast]; exact_mod_cast hn
    have : (1 : ℝ) ≤ n / 2 ^ (22.88 : ℝ) := (one_le_div (by positivity)).2 (a.trans b)
    have : (0 : ℝ) < 1 / 2 ^ 82 := by positivity
    linarith
  rows G level n M q d h Z hl hR hM hn hq hd hh := by
    have R1 : (G.maxKeys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hR
    have q1 : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
    have d1 : (d : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hd
    have h1 : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
    have dq : (d : ℝ) * q ≤ 2 ^ 32 * 2 ^ 128 := mul_le_mul d1 q1 (Nat.cast_nonneg _) (by norm_num)
    have rest : h / 2 ^ 254 + 1.001 * (G.maxKeys : ℝ) * (1 / 2 ^ 1000 + 1.02 * (2 * 1.001 / 2 ^ 134)) ≤ 1 / 2 ^ 100 :=
      le_trans (by gcongr) (by norm_num : (2 : ℝ) ^ 128 / 2 ^ 254 + 1.001 * 2 ^ 23 * (1 / 2 ^ 1000 + 1.02 * (2 * 1.001 / 2 ^ 134)) ≤ 1 / 2 ^ 100)
    unfold bound
    rw [if_pos hl]
    refine ⟨fun hZ => ?_, fun hZ => ?_⟩
    · have f := OnBytes.figure_le (q := (0 : ℕ)) (d := (0 : ℕ)) (h := h) (R := G.maxKeys) (e := 0) (Z := Z) (a := 0) (r := 1.1185 / 2 ^ 41)
        (Nat.cast_nonneg _) le_rfl (by norm_num) (by norm_num) zero
        (by linarith [show (1 : ℝ) / 2 ^ 84 + 1 / 2 ^ 82 + 1 / 2 ^ 100 ≤ (1.1185 / 2 ^ 41) ^ 2 by norm_num]) le_rfl
      have s := counted_le hM hn h (2 * 2 ^ 128 + 2 ^ 161) (by linarith) (by norm_num)
      exact (add_le_add f s).trans (by norm_num)
    · have f := OnBytes.figure_le (q := q) (d := d) (h := h) (R := G.maxKeys) (e := 0) (Z := Z) (a := 1 / 2 ^ 47) (r := 1.0001 / 2 ^ 24)
        (Nat.cast_nonneg _) (by norm_num) (by norm_num) (le_trans (by gcongr) (by norm_num : (2 : ℝ) ^ 32 * 2 ^ 128 / 2 ^ 254 ≤ (1 / 2 ^ 47) ^ 2))
        zero (by linarith [show (1 : ℝ) / 2 ^ 48 + 1 / 2 ^ 82 + 1 / 2 ^ 100 ≤ (1.0001 / 2 ^ 24) ^ 2 by norm_num]) le_rfl
      exact (add_le_add f (stop_small hq hd hh hM hn)).trans (by norm_num)
end Refine.MoulinMajorityFull.Blame
