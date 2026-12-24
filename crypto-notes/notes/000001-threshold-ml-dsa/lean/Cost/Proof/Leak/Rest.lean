import Cost.Proof.Leak.Draw
import Cost.Proof.Short.Centre
/-! # The rest from computed marks -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Common.Gauss Real
open scoped ENNReal
open Common.Ladder (below classMass)
open Cost.Ladder (tail both_tails)

/-! ## The running sums -/
def upTo (l : List ℕ) (i : ℕ) : ℕ := ∑ j ∈ range (i + 1), if 9 ∣ i - j then l.getD j 0 else 0
theorem upTo_step (l : List ℕ) (i : ℕ) : upTo l i = l.getD i 0 + upTo l (i - 9) * if 9 ≤ i then 1 else 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 9 := ⟨i - 9, by omega⟩
    rw [upTo, upTo, show m + 9 + 1 = m + 1 + 9 by omega, sum_range_add, Nat.add_sub_cancel, mul_one, add_comm]
    congr 1
    · rw [sum_eq_single 8 (fun x hx e => if_neg (by have := mem_range.1 hx; omega)) (by simp), if_pos (by omega)]
    · exact sum_congr rfl fun j hj => if_congr (by have := mem_range.1 hj; omega) rfl rfl
  · rw [upTo, sum_eq_single i (fun x hx e => if_neg (by have := mem_range.1 hx; omega)) (by simp), if_pos (by omega), mul_zero, add_zero]
theorem upTo_append (l : List ℕ) (w : ℕ) {i : ℕ} (h : i < l.length) : upTo (l ++ [w]) i = upTo l i :=
  sum_congr rfl fun j hj => by rw [List.getD_append _ _ _ _ (by have := mem_range.1 hj; omega)]
theorem running_spec (l : List ℕ) : (running l).length = l.length ∧ ∀ i < l.length, (running l).getD i 0 = upTo l i := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, nofun⟩
  | append_singleton l w ih =>
    have e : running (l ++ [w]) = running l ++ [w + (running l).getD ((running l).length - 9) 0 * if 9 ≤ (running l).length then 1 else 0] := by
      simp only [running, List.foldl_append, List.foldl_cons, List.foldl_nil]; congr
    rw [e]
    refine ⟨by simp [ih.1], fun i hi => ?_⟩
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · rw [List.getD_append _ _ _ _ (ih.1 ▸ h), ih.2 i h, upTo_append _ _ h]
    · rw [List.getD_append_right _ _ _ _ ih.1.le, ih.1, Nat.sub_self, List.getD_cons_zero, upTo_step, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
        List.getD_cons_zero]
      split_ifs with h
      · rw [ih.2 _ (by omega), upTo_append _ _ (by omega)]
      · simp
theorem marks_get (l : List ℕ) {i : ℕ} (h : i < l.length) :
    (marks l).getD i 0 = upTo l i * 2 ^ 640 / max 1 (upTo l (l.length - 1 - (l.length - 1 - i) % 9)) := by
  rw [marks, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range, (running_spec l).2 i h, (running_spec l).2 _ (by omega)]

/-! ## Masses of sets -/
section
variable {σ u : ℝ}
def mass (σ u : ℝ) (S : Set ℤ) : ℝ := ∑' z : ℤ, S.indicator (fun z => rho σ (z - u)) z
theorem ind_nonneg (S : Set ℤ) (z : ℤ) : 0 ≤ S.indicator (fun z : ℤ => rho σ (z - u)) z := Set.indicator_nonneg (fun _ _ => (rho_pos ..).le) _
theorem summable_ind (hσ : 0 < σ) (S : Set ℤ) : Summable (S.indicator fun z : ℤ => rho σ (z - u)) := (summable_rho hσ u).indicator S
theorem mass_nonneg (S : Set ℤ) : 0 ≤ mass σ u S := tsum_nonneg (ind_nonneg S)
theorem mass_mono (hσ : 0 < σ) {S S' : Set ℤ} (h : S ⊆ S') : mass σ u S ≤ mass σ u S' :=
  (summable_ind hσ S).tsum_le_tsum (fun z => Set.indicator_le_indicator_of_subset h (fun _ => (rho_pos ..).le) z) (summable_ind hσ S')
theorem le_mass (hσ : 0 < σ) {S : Set ℤ} {z : ℤ} (h : z ∈ S) : rho σ (z - u) ≤ mass σ u S :=
  (Set.indicator_of_mem h fun z : ℤ => rho σ (z - u)).ge.trans ((summable_ind hσ S).le_tsum z fun _ _ => ind_nonneg S _)
theorem gauss_set (hσ : 0 < σ) (S : Set ℤ) : ∑' z, S.indicator (gauss σ u) z = .ofReal (mass σ u S / theta σ u) := by
  have t := theta_pos hσ u
  rw [mass, ← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg (fun z => div_nonneg (ind_nonneg S z) t.le) ((summable_ind hσ S).div_const _)]
  refine tsum_congr fun z => ?_
  by_cases h : z ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, gauss_apply hσ.ne']
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_div, ENNReal.ofReal_zero]
theorem below_mass (hσ : 0 < σ) (x : ℤ) : below 9 (gauss σ u) x = mass σ u {z | z ≤ x ∧ 9 ∣ x - z} / mass σ u {z | 9 ∣ x - z} := by
  have t := theta_pos hσ u
  have a : ∑' k : ℕ, gauss σ u (x - (9 : ℕ) * k) = ∑' z, {z | z ≤ x ∧ 9 ∣ x - z}.indicator (gauss σ u) z := by
    rw [← Function.Injective.tsum_eq (g := fun k : ℕ => x - (9 : ℕ) * k) (fun a b e => by simp only at e; omega) fun z hz => by
      have := Set.mem_of_indicator_ne_zero hz
      exact ⟨((x - z) / 9).toNat, by obtain ⟨h, h'⟩ := this; simp only; omega⟩]
    exact tsum_congr fun k => (Set.indicator_of_mem (by constructor <;> omega) _).symm
  have b : classMass 9 (gauss σ u) x = ∑' z, {z | 9 ∣ x - z}.indicator (gauss σ u) z := by
    rw [classMass, ← Function.Injective.tsum_eq (f := {z | 9 ∣ x - z}.indicator (gauss σ u)) (g := fun k : ℤ => x + (9 : ℕ) * k) (fun a b e => by simp only at e; omega) fun z hz => by
      have : 9 ∣ x - z := (Set.mem_of_indicator_ne_zero hz : z ∈ {z | 9 ∣ x - z})
      exact ⟨(z - x) / 9, by simp only; omega⟩]
    exact tsum_congr fun k => (Set.indicator_of_mem (show x + (9 : ℕ) * k ∈ {z | 9 ∣ x - z} from show (9 : ℤ) ∣ x - (x + (9 : ℕ) * k) by omega) _).symm
  rw [below, a, b, gauss_set hσ, gauss_set hσ, ENNReal.toReal_div, ENNReal.toReal_ofReal (div_nonneg (mass_nonneg _) t.le),
    ENNReal.toReal_ofReal (div_nonneg (mass_nonneg _) t.le), div_div_div_cancel_right₀ t.ne']
theorem mass_window (hσ : 0 < σ) (T : ℕ) (S : Set ℤ) :
    |∑ j ∈ range (2 * T + 1), S.indicator (fun z : ℤ => rho σ (z - u)) ((j : ℤ) - T) - mass σ u S| ≤ mass σ u {z | T < z.natAbs} := by
  let W : Finset ℤ := (range (2 * T + 1)).image fun j : ℕ => (j : ℤ) - T
  have mem (z : ℤ) : z ∈ W ↔ z.natAbs ≤ T := by
    simp only [W, mem_image, mem_range]
    exact ⟨by rintro ⟨j, h, rfl⟩; omega, fun h => ⟨(z + T).toNat, by omega, by omega⟩⟩
  have e : ∑ j ∈ range (2 * T + 1), S.indicator (fun z : ℤ => rho σ (z - u)) ((j : ℤ) - T) = mass σ u (S ∩ W) := by
    rw [mass, tsum_eq_sum (s := W) fun z hz => Set.indicator_of_notMem (fun h => hz h.2) _, sum_image fun a _ b _ e => by omega]
    refine sum_congr rfl fun j hj => ?_
    have : (j : ℤ) - T ∈ (W : Set ℤ) := mem_image_of_mem _ hj
    by_cases h : (j : ℤ) - T ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show _ ∈ S ∩ W from ⟨h, this⟩)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun x => h x.1]
  have s : mass σ u S ≤ mass σ u (S ∩ W) + mass σ u {z | T < z.natAbs} := by
    rw [mass, mass, mass, ← (summable_ind hσ _).tsum_add (summable_ind hσ _)]
    refine (summable_ind hσ _).tsum_le_tsum (fun z => ?_) ((summable_ind hσ _).add (summable_ind hσ _))
    by_cases h : z ∈ S
    · by_cases h' : z.natAbs ≤ T
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show z ∈ S ∩ W from ⟨h, (mem z).2 h'⟩)]; exact le_add_of_nonneg_right (ind_nonneg _ _)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show z ∈ {z : ℤ | T < z.natAbs} from not_le.1 h')]; exact le_add_of_nonneg_left (ind_nonneg _ _)
    · rw [Set.indicator_of_notMem h]; exact add_nonneg (ind_nonneg _ _) (ind_nonneg _ _)
  have := mass_mono (u := u) hσ (Set.inter_subset_left (s := S) (t := W))
  have := mass_nonneg (σ := σ) (u := u) {z | T < z.natAbs}
  rw [e, abs_le]; constructor <;> linarith
theorem rho_past {k : ℝ} {n : ℕ} (hσ : 0 < σ) {T : ℝ} (hk : 0 ≤ k) (hT : k * σ ≤ T) (h : n * 0.6931471808 ≤ k ^ 2 / 2) : rho σ T ≤ 1 / 2 ^ n := by
  have l := Real.log_two_lt_d9
  rw [show (1 : ℝ) / 2 ^ n = Real.exp (-(n * Real.log 2)) by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div], rho]
  refine Real.exp_le_exp.2 ?_
  rw [div_le_iff₀ (by positivity)]
  have : (k * σ) ^ 2 ≤ T ^ 2 := by gcongr
  have : n * Real.log 2 ≤ k ^ 2 / 2 := (mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg n)).trans h
  nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ 2 * σ ^ 2 by positivity)]
theorem mass_tail (h6 : 6 ≤ σ) (h25 : σ ≤ 25) (hu : |u| ≤ 1) {T : ℕ} (hT : 28 * σ ≤ T) : mass σ u {z | T < z.natAbs} ≤ 1 / 2 ^ 556 := by
  have s0 : 0 < σ := by linarith
  have t := theta_pos s0 u
  have a := both_tails s0.ne' hu T
  rw [gauss_set s0, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by have := rho_pos σ T; positivity), div_le_iff₀ t] at a
  have b := rho_past (n := 565) s0 (by norm_num) hT (by norm_num)
  have c := (theta_mem one_pos (by linarith) u : _ ∧ theta σ u ≤ _).2
  have d := delta_lt_one le_rfl; have d0 := delta_nonneg 1
  have e : √(2 * π) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have f : σ * √(2 * π) * (1 + delta 1) ≤ 25 * 3 * 2 := by gcongr; linarith
  have : 2 * rho σ T * theta σ u ≤ 2 * (1 / 2 ^ 565) * (25 * 3 * 2) := by have := rho_pos σ T; gcongr; linarith
  refine a.trans (this.trans (by norm_num))
theorem class_half (h6 : 6 ≤ σ) (h0 : 0 ≤ u) (h1 : u ≤ 1) (x : ℤ) : 1 / 2 ≤ mass σ u {z | 9 ∣ x - z} := by
  have s0 : 0 < σ := by linarith
  refine le_trans ?_ (le_mass s0 (z := (x + 4) % 9 - 4) (show (9 : ℤ) ∣ _ by omega))
  have a : (-4 : ℝ) ≤ (((x + 4) % 9 - 4 : ℤ) : ℝ) := by exact_mod_cast (by omega : (-4 : ℤ) ≤ (x + 4) % 9 - 4)
  have b : (((x + 4) % 9 - 4 : ℤ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : (x + 4) % 9 - 4 ≤ (4 : ℤ))
  generalize (((x + 4) % 9 - 4 : ℤ) : ℝ) = z at *
  refine le_trans ?_ (Real.add_one_le_exp _)
  have : (z - u) ^ 2 / (2 * σ ^ 2) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [neg_div]; linarith
theorem tail_six (h6 : 6 ≤ σ) (hu : |u| ≤ 1) (T : ℕ) :
    ∑' z, {z : ℤ | T < z.natAbs}.indicator (Common.Ladder.rest σ u) z ≤ .ofReal (20 * rho σ T) := by
  have h0 : σ ≠ 0 := by linarith
  have s : Common.Ladder.slack σ ≤ 1 / 2 ^ 10 := (Cost.Ladder.slack_anti (by norm_num) h6).trans (by
    have := Common.Ladder.slack_le 6 10 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); linarith)
  have k : (9 : ℝ≥0∞) * .ofReal (1 - Common.Ladder.slack σ)⁻¹ ≤ 10 := by
    rw [show (9 : ℝ≥0∞) = .ofReal 9 by norm_num, show (10 : ℝ≥0∞) = .ofReal 10 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by norm_num at s ⊢; linarith)]; norm_num at s ⊢; linarith
  have r (x : ℤ) : Common.Ladder.rest σ u x ≤ 10 * gauss σ u x := by
    have h1 : Common.Ladder.rest σ u x ≤ 9 * conv Common.Ladder.nine (Common.Ladder.rest σ u) x := by
      exact_mod_cast (Common.Ladder.deconvolution.1 4 _ ((Common.Ladder.deconvolution.2 σ u h0).2 _) (.inl (Common.Ladder.deconvolution.2 σ u h0).1)).2.2.1 x
    refine h1.trans ((mul_le_mul' le_rfl ((Common.Ladder.gaussians σ u (by linarith)).2.1 x)).trans ?_)
    rw [← mul_assoc]; exact mul_le_mul' k le_rfl
  calc _ ≤ ∑' x : ℤ, 10 * {x : ℤ | T < x.natAbs}.indicator (gauss σ u) x := ENNReal.tsum_le_tsum fun x => by
          by_cases e : T < x.natAbs
          · simp only [Set.indicator_of_mem (show x ∈ {x : ℤ | T < x.natAbs} from e)]; exact r x
          · rw [Set.indicator_of_notMem (show x ∉ {x : ℤ | T < x.natAbs} from e)]; exact zero_le
    _ ≤ 10 * (2 * .ofReal (rho σ T)) := by rw [ENNReal.tsum_mul_left]; gcongr; exact both_tails h0 hu T
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring

/-! ## The marks -/
variable {l : List ℕ} {T : ℕ} {K : ℝ} (h6 : 6 ≤ σ) (h25 : σ ≤ 25) (h0 : 0 ≤ u) (h1 : u ≤ 1) (hT : 28 * σ ≤ T) (hT' : T ≤ 730) (hK : 2 ^ 608 ≤ K)
  (hl : l.length = 2 * T + 1) (hw : ∀ i < 2 * T + 1, |(l.getD i 0 : ℝ) - K * rho σ ((i : ℝ) - T - u)| ≤ 2 ^ 40)
include h6 h25 h0 h1 hT hT' hK hw
theorem sum_near (S : Set ℤ) : |((∑ j ∈ range (2 * T + 1), if (j : ℤ) - T ∈ S then l.getD j 0 else 0 : ℕ) : ℝ) - K * mass σ u S| ≤ K / 2 ^ 555 := by
  have K0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have a := (mass_window (u := u) (by linarith : 0 < σ) T S).trans (mass_tail h6 h25 (abs_le.2 ⟨by linarith, h1⟩) hT)
  have b : |((∑ j ∈ range (2 * T + 1), if (j : ℤ) - T ∈ S then l.getD j 0 else 0 : ℕ) : ℝ) -
      K * ∑ j ∈ range (2 * T + 1), S.indicator (fun z : ℤ => rho σ (z - u)) ((j : ℤ) - T)| ≤ (2 * T + 1 : ℕ) * 2 ^ 40 := by
    rw [Nat.cast_sum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 40) fun j hj => ?_).trans (by rw [card_range, nsmul_eq_mul]))
    split_ifs with h
    · rw [Set.indicator_of_mem h]; push_cast; exact hw j (mem_range.1 hj)
    · rw [Set.indicator_of_notMem h]; simp
  have c : ((2 * T + 1 : ℕ) : ℝ) * 2 ^ 40 ≤ K / 2 ^ 556 := by
    have : ((2 * T + 1 : ℕ) : ℝ) ≤ 2 ^ 11 := by exact_mod_cast (by omega : 2 * T + 1 ≤ 2 ^ 11)
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ (2 : ℝ) ^ 11 * 2 ^ 40 * 2 ^ 556 := by gcongr
      _ ≤ 2 ^ 608 := by norm_num
      _ ≤ K := hK
  have d := mul_le_mul_of_nonneg_left a K0.le
  rw [← abs_of_pos K0, ← abs_mul, abs_of_pos K0, mul_sub] at d
  have e : K * (1 / 2 ^ 556) + K / 2 ^ 556 = K / 2 ^ 555 := by ring
  rw [abs_le] at *; constructor <;> linarith [b.1, b.2, d.1, d.2]
include hl
theorem mark_near {i : ℕ} (hi : i < 2 * T + 1) : (marks l).getD i 0 ≤ 2 ^ 640 ∧
    |((marks l).getD i 0 : ℝ) / 2 ^ 640 - below 9 (gauss σ u) ((i : ℤ) - T)| ≤ 1 / 2 ^ 551 := by
  have s0 : 0 < σ := by linarith
  have K0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have a := sum_near h6 h25 h0 h1 hT hT' hK hw {z | z ≤ (i : ℤ) - T ∧ 9 ∣ (i : ℤ) - T - z}
  have b := sum_near h6 h25 h0 h1 hT hT' hK hw {z | 9 ∣ (i : ℤ) - T - z}
  have wide (k : ℕ) (hk : k < 2 * T + 1) (S : Set ℤ) (h : ∀ j < 2 * T + 1, (j : ℤ) - T ∈ S ↔ j ≤ k ∧ 9 ∣ k - j) :
      (∑ j ∈ range (2 * T + 1), if (j : ℤ) - T ∈ S then l.getD j 0 else 0) = upTo l k := by
    rw [upTo, ← sum_subset (range_subset_range.2 (show k + 1 ≤ 2 * T + 1 by omega)) fun j hj hj' =>
      if_neg fun p => hj' (mem_range.2 (by have := (h j (mem_range.1 hj)).1 p; omega))]
    exact sum_congr rfl fun j hj => have := mem_range.1 hj; if_congr ((h j (by omega)).trans (and_iff_right (by omega))) rfl rfl
  have le' (S S' : Set ℤ) (h : S ⊆ S') : (∑ j ∈ range (2 * T + 1), if (j : ℤ) - T ∈ S then l.getD j 0 else 0) ≤
      ∑ j ∈ range (2 * T + 1), if (j : ℤ) - T ∈ S' then l.getD j 0 else 0 :=
    sum_le_sum fun j _ => by split_ifs with p q; exacts [le_rfl, absurd (h p) q, Nat.zero_le _, le_rfl]
  have le := le' {z | z ≤ (i : ℤ) - T ∧ 9 ∣ (i : ℤ) - T - z} {z | 9 ∣ (i : ℤ) - T - z} fun _ h => h.2
  rw [wide i hi _ fun j hj => by simp only [Set.mem_setOf_eq]; omega] at a le
  rw [wide (2 * T + 1 - 1 - (2 * T + 1 - 1 - i) % 9) (by omega) _ fun j hj => by simp only [Set.mem_setOf_eq]; omega] at b le
  rw [marks_get l (hl ▸ hi), hl, below_mass s0]
  have N0 := mass_nonneg (σ := σ) (u := u) {z | z ≤ (i : ℤ) - T ∧ 9 ∣ (i : ℤ) - T - z}
  have ND := mass_mono (u := u) s0 (show {z | z ≤ (i : ℤ) - T ∧ 9 ∣ (i : ℤ) - T - z} ⊆ {z | 9 ∣ (i : ℤ) - T - z} from fun _ h => h.2)
  have D := class_half h6 h0 h1 ((i : ℤ) - T)
  generalize upTo l i = s at *
  generalize upTo l (2 * T + 1 - 1 - (2 * T + 1 - 1 - i) % 9) = c at *
  generalize mass σ u {z | z ≤ (i : ℤ) - T ∧ 9 ∣ (i : ℤ) - T - z} = N at *
  generalize mass σ u {z | 9 ∣ (i : ℤ) - T - z} = D' at *
  have small : K / 2 ^ 555 ≤ K / 4 := div_le_div_of_nonneg_left K0.le (by norm_num) (by norm_num)
  have c4 : K / 4 ≤ c := by have := (abs_le.1 b).1; nlinarith
  have c1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ c := le_trans (by rw [le_div_iff₀ (by norm_num)]; exact le_trans (by norm_num) hK) c4
    exact_mod_cast this
  have c0 : (0 : ℝ) < c := by exact_mod_cast c1
  rw [max_eq_right c1]
  refine ⟨Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ le), ?_⟩
  have f := Short.ndiv_near (s * 2 ^ 640) c c1
  have g : |(s : ℝ) / c - N / D'| ≤ 1 / 2 ^ 552 := by
    have e : (s : ℝ) / c - N / D' = ((s - K * N) - N / D' * (c - K * D')) / c := by field_simp; ring
    have q : N / D' ≤ 1 := (div_le_one (by linarith)).2 ND
    have q0 : 0 ≤ N / D' := div_nonneg N0 (by linarith)
    rw [e, abs_div, abs_of_pos c0, div_le_iff₀ c0]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg q0]
    have := mul_le_mul q b (abs_nonneg _) zero_le_one
    have : K / 2 ^ 555 + 1 * (K / 2 ^ 555) = 1 / 2 ^ 552 * (K / 4) := by ring
    nlinarith [mul_le_mul_of_nonneg_left c4 (show (0 : ℝ) ≤ 1 / 2 ^ 552 by positivity)]
  have k : |((s * 2 ^ 640 / c : ℕ) : ℝ) / 2 ^ 640 - s / c| ≤ 1 / 2 ^ 640 := by
    rw [show (s : ℝ) / c = ((s * 2 ^ 640 : ℕ) : ℝ) / c / 2 ^ 640 by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_right_comm, mul_div_cancel_right₀ _ (by positivity)], ← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 640 by positivity)]
    gcongr
  have : (1 : ℝ) / 2 ^ 640 + 1 / 2 ^ 552 ≤ 1 / 2 ^ 551 := by norm_num
  linarith [abs_sub_le (((s * 2 ^ 640 / c : ℕ) : ℝ) / 2 ^ 640) ((s : ℝ) / c) (N / D')]
end

/-! ## The first mark above a uniform number -/
theorem first_ge {m : List ℕ} {N i b : ℕ} [NeZero N] (f : ℕ → ℤ) (hi : i < m.length) (hN : m.getD i 0 ≤ N) (hb : ∀ j < i, m.getD j 0 ≤ b) :
    ENNReal.ofReal (((m.getD i 0 : ℝ) - b) / N) ≤ ((unif (Fin N)).map fun r : Fin N => f (firstAbove m r.val)) (f i) := by
  rw [PMF.map_apply, tsum_fintype]
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  let S : Finset (Fin N) := {r | b ≤ r.val ∧ r.val < m.getD i 0}
  have card : m.getD i 0 - b ≤ #S := by
    rw [← Nat.card_Ico]
    refine card_le_card_of_injOn (fun x => if h : x < N then ⟨x, h⟩ else 0) (fun x hx => ?_) fun x hx y hy e => ?_
    · have := mem_Ico.1 (mem_coe.1 hx)
      simp only [dif_pos (show x < N by omega), S, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]; exact this
    · have := mem_Ico.1 (mem_coe.1 hx); have := mem_Ico.1 (mem_coe.1 hy)
      simpa only [dif_pos (show x < N by omega), dif_pos (show y < N by omega), Fin.mk.injEq] using e
  have hit (r : Fin N) (hr : r ∈ S) : firstAbove m r.val = i := by
    have := (mem_filter.1 hr).2
    rw [firstAbove, List.findIdx_eq hi]
    refine ⟨by rw [List.getD_eq_getElem _ _ hi] at this; simpa using this.2, fun j hj => ?_⟩
    have k := hb j hj
    rw [List.getD_eq_getElem _ _ (hj.trans hi)] at k
    simp; omega
  calc _ ≤ ENNReal.ofReal ((#S : ℝ) / N) := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by
        have : m.getD i 0 ≤ #S + b := by omega
        have : (m.getD i 0 : ℝ) ≤ #S + b := by exact_mod_cast this
        linarith) N0.le)
    _ = ∑ r ∈ S, unif (Fin N) r := by
        simp only [unif, PMF.uniformOfFintype_apply, sum_const, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.ofReal_div_of_pos N0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
    _ ≤ _ := (sum_congr rfl fun r hr => (if_pos (by rw [hit r hr])).symm).le.trans (sum_le_sum_of_subset (subset_univ S))
theorem restNear_of (h : MovedNear) : RestNear := fun a d x hd lo hi => by
  have P : (0 : ℤ) < 2 ^ 512 := by positivity
  have m0 := Int.emod_nonneg x P.ne'; have m1 := Int.emod_lt_of_pos x P
  obtain ⟨hl, hT, -, K, hK, -, hw⟩ := h a d (x % 2 ^ 512).toNat hd (by omega) (by omega) (by omega)
  have d0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h6 : 6 ≤ √((a : ℝ) / d) := Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ d0]; exact_mod_cast lo)
  have h25 : √((a : ℝ) / d) ≤ 25 := Real.sqrt_le_iff.2 ⟨by norm_num, by rw [div_le_iff₀ d0]; exact_mod_cast hi⟩
  have hT' : window a d ≤ 730 := by
    have : Nat.sqrt (a / d) ≤ 25 := (Nat.sqrt_le_sqrt (Nat.div_le_of_le_mul (show a ≤ d * 625 by omega))).trans (Nat.sqrt_eq' 25).le
    unfold window; omega
  have cast : (((x % 2 ^ 512).toNat : ℕ) : ℝ) = ((x % 2 ^ 512 : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg m0
  set u : ℝ := ((x % 2 ^ 512).toNat : ℕ) / 2 ^ 512 with hu
  have u0 : 0 ≤ u := by positivity
  have u1 : u ≤ 1 := by rw [hu, cast, div_le_one (by positivity)]; exact_mod_cast m1.le
  have split : (x : ℝ) / 2 ^ 512 = u + ((x / 2 ^ 512 : ℤ) : ℝ) := by
    have : ((x % 2 ^ 512 : ℤ) : ℝ) + 2 ^ 512 * ((x / 2 ^ 512 : ℤ) : ℝ) = x := by
      have := congrArg (Int.cast (R := ℝ)) (Int.emod_add_mul_ediv x ((2 : ℤ) ^ 512))
      rwa [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at this
    rw [hu, cast, ← this]; field_simp
  have mark := fun i hi => mark_near h6 h25 u0 u1 hT hT' hK hl hw (i := i) hi
  unfold restAt'
  generalize √((a : ℝ) / d) = σ at *
  generalize moved a d (base a d (window a d)) (x % 2 ^ 512).toNat = l at *
  generalize window a d = T at *
  have s0 : σ ≠ 0 := by linarith
  let q : PMF ℤ := (unif (Fin (2 ^ 640))).map fun r : Fin (2 ^ 640) => ((firstAbove (marks l) r.val : ℕ) : ℤ) + 4 - T
  rw [split, ← Short.rest_map_add s0, show ((unif (Fin (2 ^ 640))).map fun r : Fin (2 ^ 640) => (firstAbove (marks l) r.val : ℤ) + 4 - T + x / 2 ^ 512) =
    q.map (· + x / 2 ^ 512) from by rw [PMF.map_comp]; rfl]
  refine (statDist_map _ _ _).trans ?_
  have mono (y : ℤ) := (Common.Ladder.logConcave_gauss s0 u).below_mono (Common.Ladder.classMass_gauss_ne_zero s0 u 9) y
  have up : Monotone (below 9 (gauss σ u)) := monotone_int_of_le_succ fun y => by simpa using mono (y + 1)
  have G0 (y : ℤ) : 0 ≤ below 9 (gauss σ u) y := ENNReal.toReal_nonneg
  have ml : (marks l).length = 2 * T + 1 := by simp [marks, hl]
  have one (i : ℕ) (hi : i < 2 * T + 1) : Common.Ladder.rest σ u ((i : ℤ) + 4 - T) ≤ q ((i : ℤ) + 4 - T) + .ofReal (1 / 2 ^ 549) := by
    let B : ℝ := 2 ^ 640 * (below 9 (gauss σ u) ((i : ℤ) - T - 1) + 1 / 2 ^ 551)
    have B0 : 0 ≤ B := by have := G0 ((i : ℤ) - T - 1); positivity
    have f := first_ge (m := marks l) (N := 2 ^ 640) (b := ⌈B⌉₊) (fun j => (j : ℤ) + 4 - T) (ml ▸ hi) (mark i hi).1 fun j hj => by
      have k := (abs_le.1 (mark j (by omega)).2).2
      have := up (show (j : ℤ) - T ≤ (i : ℤ) - T - 1 by omega)
      have : ((marks l).getD j 0 : ℝ) ≤ B := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)] at k; simp only [B]; nlinarith
      exact_mod_cast this.trans (Nat.le_ceil B)
    rw [Common.Ladder.rest, Common.Ladder.quotient_apply (η := 4) (Common.Ladder.classMass_gauss_ne_zero s0 u _) mono]
    refine le_trans ?_ (add_le_add_left f _)
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    have k := (abs_le.1 (mark i hi).2).1
    have c := (Nat.ceil_lt_add_one B0).le
    have e : (i : ℤ) + 4 - T - (4 : ℕ) = i - T := by push_cast; ring
    have c' : (⌈B⌉₊ : ℝ) / 2 ^ 640 ≤ below 9 (gauss σ u) ((i : ℤ) - T - 1) + 1 / 2 ^ 551 + 1 / 2 ^ 640 := by
      rw [div_le_iff₀ (by positivity)]; refine c.trans (le_of_eq ?_); simp only [B]; field_simp
    have : (1 : ℝ) / 2 ^ 551 + 1 / 2 ^ 551 + 1 / 2 ^ 640 ≤ 1 / 2 ^ 549 := by norm_num
    rw [e, sub_div]; push_cast; linarith
  rw [statDist_eq_excess]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  let W : Finset ℤ := (range (2 * T + 1)).image fun j : ℕ => (j : ℤ) + 4 - T
  have T4 : 4 ≤ T := by have : (4 : ℝ) ≤ T := by linarith
                        exact_mod_cast this
  have far := rho_past (σ := σ) (k := 27.3) (n := 537) (T := ((T - 4 : ℕ) : ℝ)) (by linarith) (by norm_num) (by rw [Nat.cast_sub T4]; push_cast; linarith) (by norm_num)
  calc excess (Common.Ladder.rest σ u) q ≤ ∑' z, ({z : ℤ | T - 4 < z.natAbs}.indicator (Common.Ladder.rest σ u) z + if z ∈ W then .ofReal (1 / 2 ^ 549) else 0) :=
        ENNReal.tsum_le_tsum fun z => by
          by_cases e : T - 4 < z.natAbs
          · rw [Set.indicator_of_mem (show z ∈ {z : ℤ | T - 4 < z.natAbs} from e)]; exact tsub_le_self.trans le_self_add
          · obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < 2 * T + 1 ∧ z = (i : ℤ) + 4 - T := ⟨(z + T - 4).toNat, by omega, by omega⟩
            rw [if_pos (mem_image_of_mem _ (mem_range.2 hi))]
            exact (tsub_le_iff_left.2 (one i hi)).trans le_add_self
    _ ≤ .ofReal (20 * rho σ (T - 4 : ℕ)) + (2 * T + 1 : ℕ) * .ofReal (1 / 2 ^ 549) := by
        rw [ENNReal.tsum_add, tsum_eq_sum (s := W) fun z hz => if_neg hz, sum_congr rfl fun z hz => if_pos hz, sum_const, nsmul_eq_mul]
        refine add_le_add (tail_six h6 (abs_le.2 ⟨by linarith, u1⟩) _) (mul_le_mul' (Nat.cast_le.2 (card_image_le.trans (card_range _).le)) le_rfl)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by have := rho_pos σ (T - 4 : ℕ); positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : ((2 * T + 1 : ℕ) : ℝ) ≤ 2 ^ 11 := by exact_mod_cast (by omega : 2 * T + 1 ≤ 2 ^ 11)
        have : (20 : ℝ) * (1 / 2 ^ 537) + 2 ^ 11 * (1 / 2 ^ 549) ≤ 1 / 2 ^ 530 := by norm_num
        nlinarith [mul_le_mul_of_nonneg_right ‹((2 * T + 1 : ℕ) : ℝ) ≤ 2 ^ 11› (show (0 : ℝ) ≤ 1 / 2 ^ 549 by positivity)]
theorem restNear : RestNear := restNear_of movedNear
end Cost.Leak
