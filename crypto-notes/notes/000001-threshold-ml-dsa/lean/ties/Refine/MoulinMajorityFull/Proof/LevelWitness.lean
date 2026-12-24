import Refine.MoulinMajorityFull.Proof.ClaimCoordinatorRareAudit
import Refine.MoulinMajorityFull.Proof.ClaimStopSums
import Refine.MoulinMajorityFull.Proof.ClaimStopsBall
import Refine.MoulinMajorityFull.Proof.ClaimStopsSpent
import Refine.MoulinMajorityFull.Proof.LevelWitnessSpec
import MoulinMajority.Proof.Combined.Print
import MoulinMajority.Witness.Bytes.Kit
open Moulin MoulinMajority MoulinMajority.OnBytes
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common

theorem premisesMet : PremisesMet := by
  obtain ⟨G, k, ok, caps, -, -, n3, -, -, one⟩ := Witness.kits
  refine ⟨G, k, fun g => { toTables := g, heldTimes := fun a b => ring.center (a * b), heldLeast := ring.center, calls := .of _ },
    ⟨0, by omega⟩, ⟨0, fun _ => ⟨0, by decide +kernel⟩, 0, 0, 0⟩, ok, caps, fun _ => rfl, fun _ => .of_center _ (fun _ _ => rfl) fun _ => rfl, n3, one,
    fun _ => .ret (.inl (.shareModQ 0 0)), fun _ => trivial, fun _ => trivial⟩
namespace Numbers
theorem looks_le {M n : ℕ} (hM : M ≤ 2 ^ 73) (hn : n < 2 ^ 20) : (looksAt (2 ^ 35) (33 * 2 ^ 35) M n : ℝ) ≤ 2 ^ 161 := by
  have a : 33 * 2 ^ 35 * (n + 1) ^ 2 ≤ 33 * 2 ^ 35 * (2 ^ 20) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)
  have b : looksAt (2 ^ 35) (33 * 2 ^ 35) M n ≤ (2 ^ 41 + 2 ^ 6 + 33 * 2 ^ 35 * (2 ^ 20) ^ 2) * (128 * (2 ^ 73 + 2) + 2) +
      2 * (33 * 2 ^ 35 * (2 ^ 20) ^ 2 * (2 ^ 73 + 2)) :=
    Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_left a _) (by omega))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (max_le (by norm_num) a) (by omega)))
  exact_mod_cast b.trans (by norm_num)
theorem mu_le : spentChance Moulin.P + spentChance q + ballChance + auditChance + 2 / 2 ^ 255 ≤ 5 * (1 / 2 ^ 256) := by
  have h1 := (spentChance_le Moulin.P (Or.inl rfl)).trans (tiny 2000 (by norm_num))
  have h2 := (spentChance_le q (Or.inr rfl)).trans (tiny 2000 (by norm_num))
  have h3 := auditChance_le.trans (tiny 1000 (by norm_num))
  have h4 := ballChance_le310.trans (tiny 310 (by norm_num))
  have hx : (0 : ℝ) ≤ 1 / 2 ^ 256 := by positivity
  have : (1 : ℝ) / 2 ^ 256 / 2 ^ 8 = (1 / 2 ^ 256) / 256 := by norm_num
  rw [this] at h1 h2 h3 h4
  rw [two_255]; linarith
theorem mu_nonneg : 0 ≤ spentChance Moulin.P + spentChance q + ballChance + auditChance + 2 / 2 ^ 255 :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (spentChance_nonneg Moulin.P) (spentChance_nonneg q)) ballChance_nonneg) auditChance_nonneg) (by norm_num)
variable {M n : ℕ} (hM : M ≤ 2 ^ 73) (hn : n < 2 ^ 20)
include hM hn
set_option exponentiation.threshold 600 in
theorem big_le : stopAt (Mix.mixed (2 ^ 180) (2 ^ 32) (2 ^ 180)) M n ≤ 1 / 2 ^ 38 := by
  have m := looks_le hM hn
  generalize e : looksAt (2 ^ 35) (33 * 2 ^ 35) M n = l at m
  have A := qsearch_le (2 ^ 180) (2 ^ 32) (2 ^ 180) l _ _ (9 / 2 ^ 39) (13 / 2 ^ 24) mu_nonneg mu_le (by positivity) (by positivity)
    ((mul_le_mul_of_nonneg_right (show _ ≤ (2 : ℝ) ^ 161 + 2 * 2 ^ 180 by push_cast; linarith) (by positivity)).trans (by norm_num)) (by push_cast; norm_num)
  have C := qcollide_le (2 ^ 180) (2 ^ 32) (2 ^ 180) l (1 / 2 ^ 512) (17 / 4 * 2 ^ 106) (5 * 2 ^ 90) (1 / 2 ^ 329) (by positivity) (by positivity)
    (by positivity) (by push_cast; norm_num) (by push_cast; linarith)
    ((mul_le_mul_of_nonneg_right (show _ ≤ (2 : ℝ) ^ 183 by push_cast; linarith) (by positivity)).trans (by norm_num))
  rw [stopAt, stopBound, e]
  exact (add_le_add (max_le (by positivity) A) (max_le (by positivity) C)).trans (by norm_num)
set_option exponentiation.threshold 600 in
theorem small_le : stopAt (Mix.mixed (2 ^ 128) (2 ^ 32) (2 ^ 128)) M n ≤ 1 / 2 ^ 89 := by
  have m := looks_le hM hn
  generalize e : looksAt (2 ^ 35) (33 * 2 ^ 35) M n = l at m
  have A := qsearch_le (2 ^ 128) (2 ^ 32) (2 ^ 128) l _ _ (13 / 2 ^ 50) (13 / 2 ^ 50) mu_nonneg mu_le (by positivity) (by positivity)
    ((mul_le_mul_of_nonneg_right (show _ ≤ (2 : ℝ) ^ 161 + 2 * 2 ^ 128 by push_cast; linarith) (by positivity)).trans (by norm_num)) (by push_cast; norm_num)
  have C := qcollide_le (2 ^ 128) (2 ^ 32) (2 ^ 128) l (1 / 2 ^ 512) (17 / 4 * 2 ^ 80) (2 ^ 82) (1 / 2 ^ 350) (by positivity) (by positivity)
    (by positivity) (by push_cast; norm_num) (by push_cast; linarith)
    ((mul_le_mul_of_nonneg_right (show _ ≤ (2 : ℝ) ^ 162 by push_cast; linarith) (by positivity)).trans (by norm_num))
  rw [stopAt, stopBound, e]
  exact (add_le_add (max_le (by positivity) A) (max_le (by positivity) C)).trans (by norm_num)
set_option exponentiation.threshold 600 in
theorem counted_le (h : ℕ) (B : ℝ) (hB : 2 * (h : ℝ) + 2 ^ 161 ≤ B) (top : B ≤ 2 ^ 182) : stopAt (Gains.counted h) M n ≤ B * (5 * (1 / 2 ^ 256)) + 1 / 2 ^ 148 := by
  have m := looks_le hM hn
  generalize e : looksAt (2 ^ 35) (33 * 2 ^ 35) M n = l at m
  have u : 2 * (h : ℝ) + l ≤ B := by linarith
  have z : 0 ≤ 2 * (h : ℝ) + l := add_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have A := csearch_le h l _ _ _ mu_nonneg mu_le (mul_le_mul_of_nonneg_right u (by positivity))
  have C := ccollide_le h l (1 / 2 ^ 512) (1 / 2 ^ 148) (by positivity)
    ((mul_le_mul_of_nonneg_right (mul_le_mul (u.trans top) (u.trans top) z (by positivity)) (by positivity)).trans (by norm_num))
  rw [stopAt, stopBound, e]
  exact add_le_add (max_le (mul_nonneg (z.trans u) (by positivity)) A) (max_le (by positivity) C)
omit hM hn
theorem plain_le (q d h R : ℝ) : bound 0 0 h R 0 0 0 ≤ bound q d h R 0 0 0 := by
  unfold bound
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have := Real.sqrt_nonneg (d * q / 2 ^ 254)
  simp only [mul_zero, zero_div, Real.sqrt_zero]; linarith
theorem plain_big : bound 0 0 (2 ^ 180) (2 ^ 23) 0 0 0 ≤ 1 / 2 ^ 73 := by
  have p := (plain_le (2 ^ 128) (2 ^ 32) _ _).trans printed.2.2.1
  unfold bound at p ⊢
  simp only [mul_zero, zero_div, Real.sqrt_zero, zero_add, add_zero] at p ⊢
  generalize (1.001 : ℝ) * 2 ^ 23 * _ = T at p ⊢
  have s := Real.sqrt_nonneg ((2 : ℝ) ^ 128 / 2 ^ 254 + 1 / 2 ^ 82 + T)
  have t : T ≤ 1 / 2 ^ 81 := by
    generalize ex : (2 : ℝ) ^ 128 / 2 ^ 254 + 1 / 2 ^ 82 + T = x at p s
    have a : x ≤ √x ^ 2 := (le_total 0 x).elim (fun h => (_root_.Real.sq_sqrt h).ge) fun h => h.trans (sq_nonneg _)
    have b : √x ^ 2 ≤ (1 / 2 ^ 160 + √x) ^ 2 := pow_le_pow_left₀ s (le_add_of_nonneg_left (by norm_num)) 2
    have c : (0 : ℝ) ≤ 2 ^ 128 / 2 ^ 254 + 1 / 2 ^ 82 := by norm_num
    linarith
  have u : √((2 : ℝ) ^ 180 / 2 ^ 254 + 1 / 2 ^ 82 + T) ≤ 5 / 2 ^ 39 := (Real.sqrt_le_left (by positivity)).2 (by linarith)
  exact (pow_le_pow_left₀ (add_nonneg (by norm_num) (_root_.Real.sqrt_nonneg _)) (add_le_add le_rfl u) 2).trans (by norm_num)
end Numbers
open Refine.MoulinMajorityFull.Level.Numbers
theorem boundValues : BoundValues := fun M hM => by
  obtain ⟨p1, -, p3, -, p5⟩ := printed
  refine ⟨fun n hn => ?_, by linarith [big_le hM (show 33 < 2 ^ 20 by norm_num)]⟩
  have b := big_le hM hn
  have s := small_le hM hn
  have c := counted_le hM hn (2 ^ 180) (2 * 2 ^ 180 + 2 ^ 161) (by norm_num) (by norm_num)
  have c' := counted_le hM hn (2 ^ 128) (2 * 2 ^ 128 + 2 ^ 161) (by norm_num) (by norm_num)
  have q := (plain_le (2 ^ 128) (2 ^ 32) _ _).trans p3
  exact ⟨by linarith, by linarith, by linarith [plain_big], by linarith⟩
end Refine.MoulinMajorityFull.Level
