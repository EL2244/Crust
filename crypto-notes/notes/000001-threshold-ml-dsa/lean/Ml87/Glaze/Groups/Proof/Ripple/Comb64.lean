import Ml87.Glaze.Groups.Proof.Ripple.Defs
import Glaze.Proof.CombTable
import Glaze.Proof.Release
-- A copy of `Ml87.Glaze.Joined.Proof.Ripple.Comb64` for keys on small groups.
/-! # The comb of 64 points -/
noncomputable section
namespace Glaze.Game.Joined.Rip
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix
open Glaze.Proof Glaze.Proof.Table

namespace Short
/-- Bounds on the computed sums for `k = 1, …, 64`, in units of `2⁻⁶⁴`. -/
def marks : List ℕ :=
  [19687679, 8809466, 7054340, 19574938, 30273543, 35086858,
   51334376, 80040398, 171040112, 519856924, 310790424, 659059601,
   1083547071, 4595757781, 4507723305, 17730548437, 11485154183, 105645959999,
   438597833671, 622318777390, 2476986446918, 861860427712, 1189419122595, 825327733611,
   1668264266247, 637442038447, 2019285813081, 199824342744, 830336238799, 7769191413308684251,
   28283046851284994559, 41194104508991150566, 22382796803968024754, 24232112838328622392, 39976269431114657226, 21892497126369222841,
   38885362227014292910, 50248113508841625914, 38277960471173128777, 60833005784134540711, 84212364225185403047, 86400340390365966174,
   112375932534272405898, 167314733521821001178, 209196724629775205949, 242106448634753577248, 300276741637627838592, 355319928434798947915,
   340138815123659824323, 257395401159623410668, 236302057020713578235, 290572126961098356321, 286242264284522755044, 253612279097192790687,
   265982321244523187390, 267967895862256844973, 256145347002788752564, 259767329997475259438, 255989932054144022170, 253077445380610957135,
   252468678463117985356, 251144380177767163906, 246114994346948558211, 242509289918140913535]
theorem run_ok : start shortComb (run marks sc) = true := by rw [← runBack_eq]; decide +kernel
theorem growth_ok : 8872557 * (sc : ℤ) ≤ (shortComb.map fun n => (growth n).re).sum * 100000 ∧
    (shortComb.map fun n => (growth n).re).sum * 100000 ≤ 8872558 * (sc : ℤ) := by decide +kernel
theorem range_ok : shortComb.length = 64 ∧ marks.length = 64 ∧ ∀ n ∈ shortComb, n < den := by decide +kernel
def decay : ℝ := 1069394856400 / 2 ^ 40
def mass (k : ℕ) : ℕ := 1069394856400 ^ (k * k) * 2 ^ 100 / 2 ^ (40 * (k * k)) + 1
theorem mass_ok : ((List.range 64).map fun i => (marks.getD i 0 + 47300) * mass (i + 1)).sum ≤ 6171 * 10 ^ 35 := by decide +kernel

theorem sum_table {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∑ J : Fin 64, f (shortComb.getD J 0) = (shortComb.map f).sum := by
  have h := range_ok.1
  generalize shortComb = l at h ⊢
  rw [← Fin.sum_univ_fun_getElem l f]
  revert h
  generalize 64 = N
  rintro rfl
  exact sum_congr rfl fun J _ => by simp
theorem entry_lt (J : Fin 64) : shortComb.getD J 0 < den := by
  have : (J : ℕ) < shortComb.length := by rw [range_ok.1]; exact J.2
  rw [List.getD_eq_getElem _ _ this]
  exact range_ok.2.2 _ (List.getElem_mem _)
/-- The sum of `e^{ε_J}`. -/
theorem total_near : |∑ J, exp (shortTable J) - 88.725575| ≤ 6 / 10 ^ 6 := by
  have s0 := sc_pos
  have h : |∑ J, exp (shortTable J) - ∑ J : Fin 64, ((growth (shortComb.getD J 0)).re : ℝ) / sc| ≤ 64 * (1 / 10 ^ 19) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (1 / 10 ^ 19) fun J _ => ?_).trans (by simp))
    have := (Complex.abs_re_le_norm _).trans (growth_near (entry_lt J))
    rw [abs_sub_comm]
    simpa only [Complex.sub_re, Complex.div_natCast_re, Complex.ofReal_re, ← GaussianInt.intCast_re, shortTable] using this
  rw [← sum_div, ← Int.cast_sum, sum_table fun n => (growth n).re] at h
  obtain ⟨a, b⟩ := growth_ok
  generalize (shortComb.map fun n => (growth n).re).sum = y at h a b
  have a' : 88.72557 ≤ (y : ℝ) / sc := by
    rw [le_div_iff₀ s0]
    have : (8872557 : ℝ) * sc ≤ y * 100000 := by exact_mod_cast a
    linarith
  have b' : (y : ℝ) / sc ≤ 88.72558 := by
    rw [div_le_iff₀ s0]
    have : (y : ℝ) * 100000 ≤ 8872558 * sc := by exact_mod_cast b
    linarith
  rw [abs_le] at h ⊢
  constructor <;> norm_num at h ⊢ <;> linarith [h.1, h.2]
theorem coeff_le {i : ℕ} (hi : i < 64) : ‖coeff shortTable (i + 1)‖ ≤ (marks.getD i 0 + 47300 : ℝ) / 2 ^ 64 / 88.7255 := by
  have s0 := sc_pos
  have sc' : (sc : ℂ) ≠ 0 := by exact_mod_cast s0.ne'
  have r := run_spec marks sc _ ((start_eq shortComb (run marks sc)).symm.trans run_ok) i (by rw [range_ok.2.1]; exact hi)
  rw [List.map_map, ← sum_table, map_sum] at r
  set n : Fin 64 → ℕ := fun J => shortComb.getD J 0
  have r' : ‖∑ J, (growth (n J) : ℂ) / sc * ((turn (n J) : ℂ) / sc) ^ (i + 1)‖ ≤ (marks.getD i 0 : ℝ) / 2 ^ 64 := by
    have : ∑ J, (growth (n J) : ℂ) / sc * ((turn (n J) : ℂ) / sc) ^ (i + 1) =
        (∑ J, (growth (n J) : ℂ) * (turn (n J) : ℂ) ^ (i + 1)) / (sc * sc ^ (i + 1)) := by
      rw [sum_div]; exact sum_congr rfl fun J _ => by rw [div_pow]; field_simp
    rw [this, norm_div, norm_mul, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    simpa only [Function.comp_def, map_mul, map_pow] using r
  have d : ‖∑ J, (growth (n J) : ℂ) / sc * ((turn (n J) : ℂ) / sc) ^ (i + 1) -
      ∑ J, (exp (n J * unit) : ℝ) * Table.phase (n J) ^ (i + 1)‖ ≤ 64 * (193 / 10 ^ 19) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (193 / 10 ^ 19) fun J _ => ?_).trans (by simp))
    refine (pow_near (by norm_num) (growth_near (entry_lt J)) ?_ (turn_near (entry_lt J)) (norm_phase _) (i + 1)
      (by omega)).trans ?_
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_entry_le (entry_lt J)
    · have : (i : ℝ) ≤ 63 := by exact_mod_cast (by omega : i ≤ 63)
      push_cast; linarith
  have num : ‖∑ J, (exp (n J * unit) : ℝ) * Table.phase (n J) ^ (i + 1)‖ ≤ (marks.getD i 0 + 47300 : ℝ) / 2 ^ 64 := by
    have := norm_sub_norm_le (∑ J, (exp (n J * unit) : ℝ) * Table.phase (n J) ^ (i + 1))
      (∑ J, (growth (n J) : ℂ) / sc * ((turn (n J) : ℂ) / sc) ^ (i + 1))
    rw [norm_sub_rev] at this
    rw [add_div]
    have : (64 : ℝ) * (193 / 10 ^ 19) ≤ 47300 / 2 ^ 64 := by norm_num
    linarith
  have t := (abs_le.1 total_near).1
  have e : coeff shortTable (i + 1) = (∑ J, (exp (n J * unit) : ℝ) * Table.phase (n J) ^ (i + 1)) /
      ((∑ J, exp (shortTable J) : ℝ) : ℂ) := by
    rw [coeff, Complex.ofReal_sum]
    congr 1
    exact sum_congr rfl fun J _ => by rw [← term_eq]; simp only [shortTable, n, Nat.cast_add, Nat.cast_one]
  rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  gcongr
  linarith
end Short
open Short

/-- The first frequency. -/
theorem freq_mem : 9.0647202836 ≤ 2 * π / log 2 ∧ 2 * π / log 2 ≤ 9.0647202837 := by
  have l := log_two_pos'
  have := log_two_near
  simp only [lnTwo, sc, abs_le] at this
  have p := pi_gt_d20; have p' := pi_lt_d20
  rw [le_div_iff₀ l, div_le_iff₀ l]
  norm_num at this p p' ⊢
  constructor <;> linarith [this.1, this.2]
theorem freq_eq (k : ℕ) : freq k = k * (2 * π / log 2) := by rw [freq]; push_cast; ring

namespace Short
theorem damped (i : ℕ) : exp (-freq (i + 1) ^ 2 * 0.026 ^ 2 / 2) ≤ decay ^ ((i + 1) * (i + 1)) := by
  set a : ℝ := (2 * π / log 2) ^ 2 * 0.026 ^ 2 / 2 with ha
  have a0 : 0.0277731728 ≤ a := by
    have := freq_mem.1
    calc (0.0277731728 : ℝ) ≤ 9.0647202836 ^ 2 * 0.026 ^ 2 / 2 := by norm_num
      _ ≤ a := by rw [ha]; gcongr
  have r : exp (-a) ≤ decay := by
    have s := Real.sum_le_exp_of_nonneg (x := 0.0277731728) (by norm_num) 8
    have m := exp_le_exp.2 a0
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by unfold decay; positivity)]
    refine le_trans ?_ (s.trans m)
    simp only [sum_range_succ, decay, Nat.factorial]
    norm_num
  calc exp (-freq (i + 1) ^ 2 * 0.026 ^ 2 / 2) = exp (-a) ^ ((i + 1) * (i + 1)) := by
        rw [← exp_nat_mul, ha, freq]; congr 1; push_cast; ring
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le r _
theorem decay_le (k : ℕ) : decay ^ (k * k) ≤ mass k / 2 ^ 100 := by
  rw [le_div_iff₀ (by positivity), mass, decay, div_pow, ← pow_mul, div_mul_eq_mul_div]
  have := Nat.lt_floor_add_one (((1069394856400 ^ (k * k) * 2 ^ 100 : ℕ) : ℝ) / ((2 ^ (40 * (k * k)) : ℕ) : ℝ))
  rw [Nat.floor_div_eq_div] at this
  generalize 1069394856400 ^ (k * k) * 2 ^ 100 / 2 ^ (40 * (k * k)) = y at this ⊢
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at this ⊢
  exact this.le
theorem root_le : 1.4142 / 2 ^ 41 ≤ (2 : ℝ) ^ (-40.5 : ℝ) := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [← rpow_natCast ((2 : ℝ) ^ (-40.5 : ℝ)), ← rpow_mul two_pos.le,
    show (-40.5 : ℝ) * (2 : ℕ) = -(81 : ℕ) by norm_num, rpow_neg two_pos.le, rpow_natCast]
  norm_num
theorem ripple_le : ripple shortTable 0.026 ≤ (2 : ℝ) ^ (-40.5 : ℝ) := by
  have r0 : 0 ≤ decay := by unfold decay; positivity
  have r1 : decay ≤ 1 := by unfold decay; norm_num
  have q : decay ^ 65 ≤ 0.51 := by unfold decay; norm_num
  set f : ℕ → ℝ := fun k => ‖coeff shortTable (k + 1)‖ * exp (-freq (k + 1) ^ 2 * 0.026 ^ 2 / 2)
  have f0 : ∀ k, 0 ≤ f k := fun k => by positivity
  have tail : ∀ k, f (k + 64) ≤ 0.51 ^ 65 * 0.51 ^ k := fun k => by
    refine (mul_le_mul (norm_coeff_le _ (by norm_num) _) (damped (k + 64)) (exp_pos _).le zero_le_one).trans ?_
    rw [one_mul, ← pow_add]
    calc decay ^ ((k + 64 + 1) * (k + 64 + 1)) ≤ decay ^ (65 * (65 + k)) := pow_le_pow_of_le_one r0 r1 (by nlinarith)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) q _
  have g : Summable fun k : ℕ => (0.51 : ℝ) ^ 65 * 0.51 ^ k := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have st : Summable fun k => f (k + 64) := .of_nonneg_of_le (fun _ => f0 _) tail g
  have t1 : ∑' k, f (k + 64) ≤ 1 / 2 ^ 61 := by
    refine (st.tsum_le_tsum tail g).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have t2 : ∑ k ∈ range 64, f k ≤ 6171 * 10 ^ 35 / (2 ^ 64 * 88.7255 * 2 ^ 100) := by
    have h : ((∑ i ∈ range 64, (marks.getD i 0 + 47300) * mass (i + 1) : ℕ) : ℝ) ≤ 6171 * 10 ^ 35 := by
      have := mass_ok
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at this
      exact_mod_cast this
    refine le_trans (sum_le_sum fun k hk => ?_) ((le_of_eq (sum_div ..).symm).trans (div_le_div_of_nonneg_right
      (by push_cast at h; exact h) (by positivity)))
    refine (mul_le_mul (coeff_le (mem_range.1 hk)) ((damped k).trans (decay_le (k + 1))) (exp_pos _).le
      (by positivity)).trans (le_of_eq ?_)
    field_simp
  refine le_trans ?_ root_le
  rw [ripple]
  change 2 * ∑' k, f k ≤ _
  rw [← ((summable_nat_add_iff 64).1 st).sum_add_tsum_nat_add 64]
  norm_num at t1 t2 ⊢
  linarith
theorem level_near : |level shortTable - 1.00003| ≤ 5 / 10 ^ 6 := by
  have t := abs_le.1 total_near
  have a := log_two_gt_d9
  have b := log_two_lt_d9
  rw [level, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> norm_num at t a b ⊢ <;> linarith [t.1, t.2]
end Short

theorem shortCombFigures : ShortComb := ⟨Short.range_ok.1, fun J => entry_range (Short.entry_lt J), level_near, Short.ripple_le⟩
theorem coef_mem (L : Line) (k : ℕ) : 0 ≤ coef L k ∧ coef L k ≤ 1 := by
  unfold coef; split_ifs
  exacts [⟨norm_nonneg _, norm_coeff_le _ (by norm_num) _⟩, ⟨norm_nonneg _, norm_coeff_le _ (by norm_num) _⟩]
theorem lev_mem (L : Line) : 0.99999 ≤ lev L ∧ lev L ≤ 1.0001 := by
  have a := abs_le.1 level_near; have b := abs_le.1 combFigures.2.2.1
  unfold lev; split_ifs <;> constructor <;> linarith [a.1, a.2, b.1, b.2]
/-- The factors of the dither sum to a few thousand. -/
theorem dither_sum : (Summable fun k : ℕ => exp (-freq (k + 1) ^ 2 * r2 / 2)) ∧ ∑' k : ℕ, exp (-freq (k + 1) ^ 2 * r2 / 2) ≤ 4096 := by
  have x1 : exp (-(1 / 1300)) < 1 := exp_lt_one_iff.2 (by norm_num)
  have g : Summable fun k : ℕ => exp 1 * exp (-(1 / 1300)) ^ k := (summable_geometric_of_lt_one (exp_pos _).le x1).mul_left _
  have le (k : ℕ) : exp (-freq (k + 1) ^ 2 * r2 / 2) ≤ exp 1 * exp (-(1 / 1300)) ^ k := by
    rw [← exp_nat_mul, ← exp_add, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, freq_eq]
    refine exp_le_exp.2 ?_
    have f : ((k + 1 : ℕ) * 9.06 : ℝ) ^ 2 ≤ ((k + 1 : ℕ) * (2 * π / log 2)) ^ 2 := by gcongr; linarith [freq_mem.1]
    have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [r2]; push_cast at f ⊢
    nlinarith [sq_nonneg ((k + 1 : ℝ) / 2600 - 1)]
  have s : Summable fun k : ℕ => exp (-freq (k + 1) ^ 2 * r2 / 2) := .of_nonneg_of_le (fun _ => (exp_pos _).le) le g
  refine ⟨s, (s.tsum_le_tsum le g).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le x1, ← div_eq_mul_inv, div_le_iff₀ (sub_pos.2 x1)]
  have e1 := exp_one_lt_d9
  have e2 : exp (-(1 / 1300)) ≤ 1300 / 1301 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (1 / 1300 : ℝ)]
  linarith
/-- After a wide normal value the comb of 128 points is flat. -/
theorem wide_ripple {L : Line} (hc : L.comb ≠ 64) {V : ℝ} (h : 0.00015 ≤ V) : 2 * ∑' k : ℕ, coef L (k + 1) * exp (-freq (k + 1) ^ 2 * V / 2) ≤ 1 / 100 := by
  set f : ℕ → ℝ := fun k => coef L (k + 1) * exp (-freq (k + 1) ^ 2 * V / 2)
  have f0 (k) : 0 ≤ f k := mul_nonneg (coef_mem L _).1 (exp_pos _).le
  have small {x : ℝ} (n : ℕ) (hx : n * 0.29 ≤ x) : exp (-x) ≤ 0.78 ^ n := by
    have e : exp (-0.29) ≤ 0.78 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp (0.29 : ℝ)]
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le e n)
    rw [← exp_nat_mul]; exact exp_le_exp.2 (by linarith)
  have tail (k : ℕ) : f (k + 47) ≤ 0.78 ^ 48 * 0.78 ^ k := by
    refine (mul_le_of_le_one_left (exp_pos _).le (coef_mem L _).2).trans ?_
    rw [← pow_add, show ((k + 47 : ℕ) : ℤ) + 1 = ((48 + k : ℕ) : ℤ) by push_cast; ring, freq_eq, neg_mul, neg_div]
    refine small _ ?_
    have a : ((48 + k : ℕ) * 9.06 : ℝ) ^ 2 ≤ ((48 + k : ℕ) * (2 * π / log 2)) ^ 2 := by gcongr; linarith [freq_mem.1]
    have b : (48 : ℝ) ≤ (48 + k : ℕ) := by exact_mod_cast Nat.le_add_right 48 k
    generalize ((48 + k : ℕ) : ℝ) = n at *
    nlinarith [mul_le_mul a h (by norm_num) (sq_nonneg _), mul_le_mul_of_nonneg_left b (show 0 ≤ n by linarith)]
  have g : Summable fun k : ℕ => (0.78 : ℝ) ^ 48 * 0.78 ^ k := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have st : Summable fun k => f (k + 47) := .of_nonneg_of_le (fun _ => f0 _) tail g
  have t1 : ∑' k, f (k + 47) ≤ 1 / 1000 := by
    refine (st.tsum_le_tsum tail g).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have t2 : ∑ k ∈ range 47, f k ≤ 47 * (1 / 10 ^ 6) := by
    refine (sum_le_card_nsmul _ _ (1 / 10 ^ 6) fun k hk => ?_).trans (by simp)
    have k1 := mem_range.1 hk
    have b : (Table.bounds.getD k 0 : ℝ) ≤ 10 ^ 13 := by exact_mod_cast (by decide +kernel : ∀ k < 47, Table.bounds.getD k 0 ≤ 10 ^ 13) k k1
    refine (mul_le_of_le_one_right (coef_mem L _).1 (exp_le_one_iff.2 (by nlinarith [sq_nonneg (freq (k + 1))]))).trans ?_
    rw [coef, if_neg hc]; push_cast
    exact (Table.coeff_le (by omega)).trans (by rw [div_div, div_le_iff₀ (by positivity)]; linarith)
  change 2 * ∑' k, f k ≤ _
  rw [← ((summable_nat_add_iff 47).1 st).sum_add_tsum_nat_add 47]
  linarith

end Glaze.Game.Joined.Rip
