import Ml87.Glaze.Game.Proof.Signing.Plan
import Ml87.Glaze.Common.Tools.GaussConv
import Ml87.Glaze.Common.Tools.GaussTail
-- A copy of `Glaze.Game.Proof.Signing.SplitTails` at the constants of ML-DSA-87.
/-! # The split of the second part: tails -/
noncomputable section
namespace Glaze.Game.Signing.Apart
open Common hiding Vec
open Common.Gauss JointTest Classical Real Prem
open Finset hiding image pi
open scoped ENNReal

theorem factor_le : (1 + delta 3) / (1 - delta 3) ≤ 1 + 2⁻¹ ^ 30 ∧ delta 3 ≤ 2⁻¹ ^ 40 := by
  have h : delta 3 ≤ 2⁻¹ ^ 40 := delta_three_le.trans (by
    rw [inv_pow, ← rpow_natCast, ← rpow_neg (by norm_num)]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  refine ⟨?_, h⟩
  rw [div_le_iff₀ (by linarith [delta_lt_one (a := 3) (by norm_num)])]
  linarith
theorem le_exp (n : ℕ) (x : ℝ) (h : 0 ≤ x) : 2.718 ^ n * (1 + x) ≤ exp (n + x) := by
  rw [exp_add, ← exp_one_pow]
  have := exp_one_gt_d9
  gcongr
  · linarith
  · linarith [add_one_le_exp x]
theorem mgf_abs {s : ℝ} (hs : 3 ≤ s) (u l : ℝ) :
    mean (gauss s u) (fun x => .ofReal (exp (l * |x - u|))) ≤ .ofReal (2.001 * exp (l ^ 2 * s ^ 2 / 2)) := by
  have h (l : ℝ) := (mgf_le_centre (by norm_num) hs u l).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right factor_le.1 (exp_pos _).le))
  calc _ ≤ mean (gauss s u) (fun x => .ofReal (exp (l * (x - u))) + .ofReal (exp (-l * (x - u)))) := mean_mono _ fun x _ => by
        rcases abs_choice ((x : ℝ) - u) with e | e <;> rw [e]
        · exact le_self_add
        · rw [mul_neg, ← neg_mul]; exact le_add_self
    _ ≤ _ := by
        rw [mean_add]
        refine (add_le_add (h l) (h (-l))).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), neg_sq]
        exact ENNReal.ofReal_le_ofReal (by linarith [exp_pos (l ^ 2 * s ^ 2 / 2)])

variable {s : ℝ}
theorem mass_le (hs : 17978 ≤ s) (u : ℝ) (x : ℤ) : gauss s u x ≤ .ofReal 45063⁻¹ := by
  refine (gauss_le (by linarith) u x).trans (ENNReal.ofReal_le_ofReal (inv_anti₀ (by norm_num) ?_))
  refine le_trans ?_ (theta_mem (a := 3) (by norm_num) (by linarith) u).1
  have h : 2.5066 ≤ √(2 * π) := le_sqrt_of_sq_le (by linarith [pi_gt_d6])
  calc (45063 : ℝ) ≤ 17978 * 2.5066 * (1 - 2⁻¹ ^ 40) := by norm_num
    _ ≤ _ := by gcongr; exact factor_le.2
theorem range_le (hs : 17978 ≤ s) (u : ℝ) (a b : ℤ) :
    mean (gauss s u) (fun x => ind (a ≤ x ∧ x ≤ b)) ≤ .ofReal ((b + 1 - a).toNat / 45063) := by
  refine (mean_ind_mem_le _ (mass_le hs u) (Icc a b : Finset ℤ) (b + 1 - a).toNat (by rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Icc])).trans_eq' ?_ |>.trans_eq ?_
  · simp only [mem_coe, mem_Icc]
  · rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
theorem near_le (hs : 17978 ≤ s) (u : ℝ) (b : ℤ) : mean (gauss s u) (fun x => ind (|x - b| ≤ 1032)) ≤ .ofReal 0.0459 := by
  refine (mean_ind_mono _ fun x _ h => ?_).trans ((range_le hs u (b - 1032) (b + 1032)).trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [abs_le] at h; omega
  · rw [show b + 1032 + 1 - (b - 1032) = (2065 : ℕ) by omega, Int.toNat_natCast]; norm_num

/-- Chernoff's bound for a count of independent events. -/
theorem count_tail {α : Type} {n : ℕ} (p : Fin n → PMF α) (Q : Fin n → α → Prop) [∀ i x, Decidable (Q i x)] (S : Finset (Fin n)) {ε : ℝ≥0∞}
    (h : ∀ i, mean (p i) (fun x => ind (Q i x)) ≤ ε) (w : ℝ≥0∞) (k : ℕ) :
    (1 + w) ^ k * mean (each n p) (fun x => ind (k ≤ #{i ∈ S | Q i (x i)})) ≤ (1 + w * ε) ^ #S := by
  rw [← mean_mul]
  calc _ ≤ mean (each n p) fun x => ∏ i, if i ∈ S then 1 + w * ind (Q i (x i)) else 1 := mean_mono _ fun x _ => by
        rw [prod_ite_mem, univ_inter, ← prod_filter_mul_prod_filter_not S fun i => Q i (x i),
          prod_congr rfl (g := fun _ => 1 + w) fun i hi => by rw [ind_pos (mem_filter.1 hi).2, mul_one], prod_const]
        by_cases hk : k ≤ #{i ∈ S | Q i (x i)}
        · rw [ind_pos hk]
          exact mul_le_mul' (pow_le_pow_right' le_self_add hk) (one_le_prod' fun _ _ => le_self_add)
        · rw [ind_neg hk, mul_zero]; exact zero_le
    _ = ∏ i, mean (p i) fun x => if i ∈ S then 1 + w * ind (Q i x) else 1 := mean_each_prod p fun i x => if i ∈ S then 1 + w * ind (Q i x) else 1
    _ ≤ ∏ i, if i ∈ S then 1 + w * ε else 1 := prod_le_prod' fun i _ => by
        split_ifs
        · rw [mean_add, mean_const, mean_mul]; gcongr; exact h i
        · rw [mean_const]
    _ = _ := by rw [prod_ite_mem, univ_inter, prod_const]
theorem count_le {α : Type} {n : ℕ} (p : Fin n → PMF α) (Q : Fin n → α → Prop) [∀ i x, Decidable (Q i x)] (S : Finset (Fin n))
    (h : ∀ i, mean (p i) (fun x => ind (Q i x)) ≤ .ofReal 0.0459) (w c : ℝ) (k N : ℕ) (hw : 0 ≤ w) (hN : #S ≤ N)
    (hc : (1 + w * 0.0459) ^ N ≤ (1 + w) ^ k * c) : mean (each n p) (fun x => ind (k ≤ #{i ∈ S | Q i (x i)})) ≤ .ofReal c := by
  have e : (1 + ENNReal.ofReal w) ^ k = .ofReal ((1 + w) ^ k) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one hw, ENNReal.ofReal_one]
  refine (ENNReal.mul_le_mul_iff_right (a := (1 + .ofReal w) ^ k) (by positivity) (by finiteness)).1 ?_
  refine (count_tail p Q S h _ k).trans ((pow_le_pow_right' le_self_add hN).trans ?_)
  rw [e, ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_pow (by positivity)]
  exact ENNReal.ofReal_le_ofReal hc

/-- The places near a cut. -/
def near (b m : Common.Vec 8 ℤ) : Finset (Fin (8 * 256)) := {i | |m i - b i| ≤ 1032}
theorem card_row : ∀ r : Fin 8, #{i : Fin (8 * 256) | i.divNat = r} ≤ 256 := by decide +kernel
set_option exponentiation.threshold 2100 in
theorem many_le (hs : 17978 ≤ s) (u : Common.Vec 8 ℝ) (b : Common.Vec 8 ℤ) :
    mean (each _ fun i => gauss s (u i)) (fun m => ind ¬ Few (near b m)) ≤ .ofReal 0.00011 := by
  have h (i) := near_le hs (u i) (b i)
  have h1 := count_le _ (fun i x => |x - b i| ≤ 1032) univ h 0.55 0.00003 141 2048 (by norm_num) (by simp) (by norm_num)
  have h2 (r : Fin 8) := count_le _ (fun i x => |x - b i| ≤ 1032) _ h 2 0.00001 31 256 (by norm_num) (card_row r) (by norm_num)
  refine (mean_ind_mono _ (E' := fun m => 141 ≤ #{i | |m i - b i| ≤ 1032} ∨
    ∃ r ∈ (univ : Finset (Fin 8)), 31 ≤ #{i ∈ ({i | i.divNat = r} : Finset (Fin (8 * 256))) | |m i - b i| ≤ 1032}) fun m _ hm => ?_).trans ?_
  · rw [Few, not_and_or, not_forall] at hm
    refine hm.imp not_le.1 fun ⟨r, hr⟩ => ⟨r, mem_univ _, ?_⟩
    rw [near, filter_comm] at hr; omega
  · refine (mean_ind_or_le ..).trans ((add_le_add h1 ((mean_ind_exists_le ..).trans (sum_le_sum fun r _ => h2 r))).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- Far from the cut, the mark changes from `m` to `y`. -/
def Moves {β : Type} (mark : ℤ → β) (b m y : ℤ) : Prop := ¬ |m - b| ≤ 1032 ∧ mark y ≠ mark m
theorem window_le (hs : 3 ≤ s) (hs' : s ≤ 23250) (u : ℝ) : mean (gauss s u) (fun x => ind (129000 ≤ |x - u|)) ≤ .ofReal 4.41e-7 := by
  have h := mgf_abs hs u 0.00024
  rw [← exp_log (x := 2.001) (by norm_num), ← exp_add] at h
  refine (chernoff _ (fun x : ℤ => |x - u|) (by norm_num) h).trans (ENNReal.ofReal_le_ofReal ?_)
  have : s ^ 2 ≤ 23250 ^ 2 := by gcongr
  calc _ ≤ exp (log 2.001 - ((15 : ℕ) + 0.3918)) := exp_le_exp.2 (by push_cast; linarith)
    _ ≤ 2.001 / (2.718 ^ 15 * (1 + 0.3918)) := by
        rw [exp_sub, exp_log (by norm_num)]; gcongr; exact le_exp 15 _ (by norm_num)
    _ ≤ _ := by norm_num
theorem step_le (v : ℤ) : ind (1900 ≤ |v|) + 2 * ENNReal.ofReal ((|v| - 1030).toNat / 45063) ≤
    .ofReal (0.00248 * exp (-19.54)) * .ofReal (exp (0.018 * |(v : ℝ) - 0|)) := by
  have e : exp (-19.54) * exp (0.018 * |(v : ℝ) - 0|) = exp (0.018 * (|(v : ℝ)| - 1030) - 1) := by
    rw [← exp_add, sub_zero]; congr 1; ring
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, e]
  set X := exp (0.018 * (|(v : ℝ)| - 1030) - 1)
  have X0 : 0 < X := exp_pos _
  have h1 : ind (1900 ≤ |v|) ≤ .ofReal (0.00001 * X) := by
    by_cases h : 1900 ≤ |v|
    · have h' : (1900 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast h
      have : exp ((14 : ℕ) + 0) ≤ X := exp_le_exp.2 (by push_cast; linarith)
      have := le_exp 14 0 le_rfl
      rw [ind_pos h, ENNReal.one_le_ofReal]
      norm_num at *; linarith
    · rw [ind_neg h]; exact zero_le
  have h2 : 0.018 * ((|v| - 1030).toNat : ℝ) ≤ X := by
    rcases le_total 0 (|v| - 1030) with h | h
    · have : ((|v| - 1030).toNat : ℝ) = |(v : ℝ)| - 1030 := by exact_mod_cast Int.toNat_of_nonneg h
      have k : _ ≤ X := add_one_le_exp _
      rw [this]; linarith
    · rw [Int.toNat_of_nonpos h]; simpa using X0.le
  refine (add_le_add h1 le_rfl).trans ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
theorem moves_le {β : Type} {mark : ℤ → β} {u : ℝ} {b : ℤ} (hs : 17978 ≤ s) (hs' : s ≤ 23250)
    (cut : ∀ y y' : ℤ, |y - u| ≤ 130900 → |y' - u| ≤ 130900 → (y ≤ b - 3 ∧ y' ≤ b - 3 ∨ b + 3 ≤ y ∧ b + 3 ≤ y') → mark y = mark y') :
    mean (gauss s u) (fun m => mean (gauss 240 m) fun y => ind (Moves mark b m y)) ≤ .ofReal 6.3e-7 := by
  have e (m : ℤ) : mean (gauss 240 m) (fun y => ind (Moves mark b m y)) = mean (gauss 240 0) fun v => ind (Moves mark b m (v + m)) := by
    rw [← zero_add (m : ℝ), ← gauss_map_add (by norm_num), mean_map]
  simp only [e]
  rw [mean_comm]
  have one (v : ℤ) : mean (gauss s u) (fun m => ind (Moves mark b m (v + m))) ≤
      .ofReal (0.00248 * exp (-19.54)) * .ofReal (exp (0.018 * |(v : ℝ) - 0|)) + .ofReal 4.41e-7 := by
    refine (mean_ind_mono _ (E' := fun m => (1900 ≤ |v| ∨ (b + 1033 ≤ m ∧ m ≤ b + |v| + 2) ∨ (b - |v| - 2 ≤ m ∧ m ≤ b - 1033)) ∨
      129000 ≤ |m - u|) fun m _ h => ?_).trans ?_
    · obtain ⟨h1, h2⟩ := h
      by_contra hc
      rw [not_or, not_or, not_le, not_le] at hc
      have hv : |(v : ℝ)| < 1900 := by exact_mod_cast hc.1.1
      refine h2 (cut _ _ ?_ (by linarith [hc.2]) ?_)
      · have := abs_add_le (v : ℝ) (m - u)
        push_cast; rw [add_sub_assoc]; linarith [hc.2]
      · have := le_abs_self v; have := neg_abs_le v
        rw [abs_le] at h1; omega
    · refine (mean_ind_or_le ..).trans (add_le_add ?_ (window_le (by linarith) hs' u))
      refine (mean_ind_or_le ..).trans (le_trans (add_le_add (mean_const ..).le ?_) (step_le v))
      rw [two_mul]
      exact (mean_ind_or_le ..).trans (add_le_add ((range_le hs ..).trans_eq (by congr 4; ring)) ((range_le hs ..).trans_eq (by congr 4; ring)))
  refine (mean_mono _ fun v _ => one v).trans ?_
  rw [mean_add_const, mean_mul]
  refine (add_le_add (mul_le_mul' le_rfl (mgf_abs (by norm_num) 0 0.018)) le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by norm_num), mul_mul_mul_comm, ← exp_add,
    show (-19.54 + 0.018 ^ 2 * 240 ^ 2 / 2 : ℝ) = -((10 : ℕ) + 0.2088) by norm_num, exp_neg]
  have := inv_anti₀ (by positivity) (le_exp 10 0.2088 (by norm_num))
  refine ENNReal.ofReal_le_ofReal ((add_le_add (mul_le_mul_of_nonneg_left this (by norm_num)) le_rfl).trans (by norm_num))

end Glaze.Game.Signing.Apart
