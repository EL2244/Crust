import Ml87.Glaze.Joined.Proof.Trials.SoundRow
-- A copy of `Glaze.Joined.Proof.Trials.Sound` at the constants of ML-DSA-87.
/-! # The test of shortness is sound -/
noncomputable section
namespace Glaze.Game.Joined.Trials
open Common hiding Vec
open Common.Gauss Classical Real
open Finset hiding image
open scoped ENNReal

theorem exp_le_pow (n : ℕ) {a : ℝ} (h : a < 1) : exp (n * a) ≤ (1 - a)⁻¹ ^ n := by
  rw [exp_nat_mul]; gcongr
  rw [le_inv_comm₀ (exp_pos _) (by linarith), ← exp_neg]; linarith [add_one_le_exp (-a)]

theorem testSound : TestSound := fun x y hx => by
  have c (w c : ℝ) (hw : 0 ≤ w) (h : w / 16476570255361 * 2.5067 ≤ c) : w / prime * √(2 * π) ≤ c :=
    le_trans (by rw [show ((prime : ℕ) : ℝ) = 16476570255361 by norm_num [prime]]; gcongr; exact root_le) h
  rcases spaced hx (r := prime / (64 * π)) (by positivity) with h | ⟨X, X0, X1, h⟩
  · refine slips_le y (w := 4.1e8) (a := (1 : ℕ) * 0.000255) (by norm_num) (by norm_num) (by norm_num) ?_
      (row_le (by norm_num) zero_le_one (by norm_num) (c _ 6.24e-5 (by norm_num) (by norm_num)) h)
    exact (mul_le_mul_of_nonneg_right (exp_le_pow 1 (by norm_num)) (by norm_num)).trans (by norm_num)
  have X2 : 0 < X := by linarith
  refine slips_le y (w := 1e7) (a := (8 : ℕ) * 0.0469) (B := 0.097) (by norm_num) (by norm_num) (by norm_num)
    ((mul_le_mul_of_nonneg_right (exp_le_pow 8 (by norm_num)) (by norm_num)).trans (by norm_num)) fun u =>
      (row_le (by norm_num) (by positivity) (Nat.ceil_pos.2 (by positivity)) (c _ 1.522e-6 (by norm_num) (by norm_num)) h u).trans (ENNReal.ofReal_le_ofReal ?_)
  have a : prime / (64 * π) / X * √(2 * π) ≤ 2.055e11 / X := by
    rw [div_mul_eq_mul_div]; gcongr
    calc _ ≤ prime / (64 * 3.1415) * (2.5067 : ℝ) := by gcongr; exacts [pi_gt_d4.le, root_le]
      _ ≤ _ := by norm_num [prime]
  have b : (1 + 1.522e-6 : ℝ) / ⌈11556570255361 / X⌉₊ ≤ (1 + 1.522e-6) / (11556570255361 / X) := by gcongr; exact Nat.le_ceil _
  calc _ ≤ (1 + 2.055e11 / X) * (1.522e-6 + (1 + 1.522e-6) / (11556570255361 / X)) + 7e-6 * (1 + 1.522e-6) := by gcongr
    _ ≤ _ := by
      rw [← le_sub_iff_add_le, one_add_div X2.ne', div_mul_eq_mul_div, div_le_iff₀ X2, div_div_eq_mul_div]
      nlinarith [mul_nonneg (sub_nonneg.2 X0) (sub_nonneg.2 X1)]

/-- A numerator of a short vector is small. -/
theorem numerator_le {x : Fin 257 → Score} {d : ℕ} (h : ShortAt x d) (t : Fin 257) : |numerators x d t| ≤ 4059135 :=
  abs_le_of_sq_le_sq ((single_le_sum (f := fun t => numerators x d t ^ 2) (fun _ _ => sq_nonneg _) (mem_univ t)).trans (h.2.le.trans (by norm_num [prime])))
    (by norm_num)
theorem eq_of_cast {a b : ℤ} (h : (a : Score) = b) (l : |b - a| < prime) : a = b :=
  (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 h) l)).symm

theorem oneFraction : OneFraction := fun x d d' h h' t => by
  refine eq_of_cast (by push_cast [numerators]; ring) ((abs_sub ..).trans_lt ?_)
  have a := mul_le_mul (show (d : ℤ) ≤ 6 by exact_mod_cast h.1.2) (numerator_le h' t) (abs_nonneg _) (by norm_num)
  have b := mul_le_mul (show (d' : ℤ) ≤ 6 by exact_mod_cast h'.1.2) (numerator_le h t) (abs_nonneg _) (by norm_num)
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
  exact (add_le_add a b).trans_lt (by norm_num [prime])

/-- An entry is a small multiple of 7 with a chance near one seventh. -/
theorem seventh_le : ENNReal.ofReal 0.1425 ≤ mean tableEntry fun n => ind (7 ∣ n ∧ |n| ≤ 190) := by
  have a : ENNReal.ofReal (1 / (7 * 1.001)) ≤ mean (gauss 32) fun n => ind (7 ∣ n) := by
    have δ : delta 32 ≤ 0.001 := (delta_le_rpow (k := (10 : ℕ)) (by norm_num) (by nlinarith [pi_sq_gt]) (by push_cast; nlinarith [pi_sq_gt, log_two_lt_d9])).trans
      (by rw [rpow_neg two_pos.le, rpow_natCast]; norm_num)
    refine le_trans ?_ ((ENNReal.tsum_le_tsum (f := fun k : ℤ => gauss 32 0 (0 + 7 * k)) fun k => le_of_eq ?_).trans (ENNReal.tsum_comp_le_tsum_of_injective (f := fun k : ℤ => 0 + 7 * k)
      (fun a b e => by simpa using e) fun n => gauss 32 0 n * ind (7 ∣ n)))
    · rw [tsum_gauss_class (by norm_num) 0 (by norm_num) 0, theta_zero_eq (s := 32) (by norm_num), Int.cast_zero, sub_zero, zero_div]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (div_le_div₀ (theta_pos (by norm_num) _).le (le_theta_zero (by norm_num))
        (by have := delta_nonneg 32; positivity) (mul_le_mul_of_nonneg_left (add_le_add_right δ 1) (by positivity))))
      field_simp; norm_num
    · rw [ind_pos (by simp), mul_one]
  have b : mean (gauss 32) (fun n => ind (7 ∣ n)) ≤ mean (gauss 32) (fun n => ind (7 ∣ n ∧ |n| ≤ 190)) + .ofReal (2 * 0.368 ^ 17) := by
    refine (mean_ind_mono _ (E' := fun n : ℤ => (7 ∣ n ∧ |n| ≤ 190) ∨ (191 : ℝ) ≤ |(n : ℝ)|) fun n _ h => ?_).trans ((mean_ind_or_le _ _ fun n : ℤ => (191 : ℝ) ≤ |(n : ℝ)|).trans
      (add_le_add_right ((tail_abs (s := 32) (T := 191) (by norm_num) (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)) _))
    · exact (le_or_gt |n| 190).imp (⟨h, ·⟩) fun l => by exact_mod_cast l
    · rw [neg_div]; gcongr; exact exp_neg_le 17 (by norm_num)
  have c : mean (gauss 32) (fun n => ind (7 ∣ n ∧ |n| ≤ 190)) ≤ mean tableEntry (fun n => ind (7 ∣ n ∧ |n| ≤ 190)) + .ofReal (381 / 2 ^ 31) := by
    have e : ENNReal.ofReal (381 / 2 ^ 31) = ∑' n : ℤ, if n ∈ Icc (-190 : ℤ) 190 then 2⁻¹ ^ 31 else 0 := by
      rw [tsum_eq_sum (s := Icc (-190 : ℤ) 190) fun n h => if_neg h, sum_congr rfl fun n h => if_pos h, sum_const, ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_pow two_pos.le, ← ENNReal.inv_pow]
      simp [div_eq_mul_inv]
    rw [e, mean, mean, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun n => ?_
    by_cases h : 7 ∣ n ∧ |n| ≤ 190
    · rw [ind_pos h, mul_one, mul_one, if_pos (mem_Icc.2 (abs_le.1 h.2))]; exact table_ge n h.2
    · simp [ind_neg h]
  have := (a.trans b).trans (add_le_add_left c _)
  rw [add_assoc, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← tsub_le_iff_right, ← ENNReal.ofReal_sub _ (by norm_num)] at this
  exact (ENNReal.ofReal_le_ofReal (by norm_num)).trans this

theorem seventh_slips {i : Score} (hi : 7 * i = 1) {G : Fin 70 → Fin 257 → ℤ} (h : ∀ j, 7 ∣ G j 0 ∧ |G j 0| ≤ 190) : Slips (Pi.single 0 i) 0 G := by
  refine (sum_le_sum (g := fun _ => 190 ^ 2) fun j _ => ?_).trans (by norm_num)
  obtain ⟨⟨m, e⟩, l⟩ := h j
  have a : (0 : Fin 70 → Score) j + ∑ t, (G j t : Score) * (Pi.single 0 i : Fin 257 → Score) t = m := by
    rw [Pi.zero_apply, zero_add, sum_eq_single 0 (fun t _ n => by rw [Pi.single_eq_of_ne n, mul_zero]) (by simp), Pi.single_eq_same, e]
    push_cast; rw [mul_right_comm, hi, one_mul]
  have := ZMod.natAbs_min_of_le_div_two prime _ m (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
  simp only [a]
  exact sq_le_sq.2 (by grind)

theorem seventhPasses : SeventhPasses := by
  have seven : (7 : Score) * 7⁻¹ = 1 := mul_inv_cancel₀ fun e => absurd ((ZMod.natCast_eq_zero_iff 7 prime).1 e) (by norm_num [prime])
  unfold SeventhPasses
  generalize (7⁻¹ : Score) = i at seven
  refine ⟨fun ⟨d, h⟩ => ?_, ?_⟩
  · have a := abs_le.1 (numerator_le h 0)
    have := eq_of_cast (a := 7 * numerators (Pi.single 0 i) d 0) (b := d) (by push_cast [numerators]; rw [Pi.single_eq_same, mul_left_comm, seven, mul_one])
      (by have := h.1.2; rw [abs_lt]; norm_num [prime]; omega)
    have := h.1.1; have := h.1.2; omega
  have one (G : Fin 70 → Fin 257 → ℤ) : ∏ j, ind (7 ∣ G j 0 ∧ |G j 0| ≤ 190) ≤ ind (Slips (Pi.single 0 i) 0 G) := by
    by_cases h : ∀ j, 7 ∣ G j 0 ∧ |G j 0| ≤ 190
    · exact (prod_le_one' fun _ _ => ind_le_one _).trans (ind_pos (seventh_slips seven h)).ge
    · obtain ⟨j, hj⟩ := not_forall.1 h
      exact (prod_eq_zero (mem_univ j) (ind_neg hj)).trans_le zero_le
  refine le_trans ?_ ((mean_each_prod (fun _ => each 257 fun _ => tableEntry) fun _ v => ind (7 ∣ v 0 ∧ |v 0| ≤ 190)).ge.trans (mean_mono _ fun G _ => one G))
  rw [mean_each_coord _ 0 fun n : ℤ => ind (7 ∣ n ∧ |n| ≤ 190), prod_const, card_univ, Fintype.card_fin]
  refine le_trans ?_ (pow_le_pow_left' seventh_le 70)
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos, show (-197 : ℝ) = -(197 : ℕ) by norm_num,
    rpow_neg two_pos.le, rpow_natCast]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end Glaze.Game.Joined.Trials
