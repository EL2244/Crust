import AllLive.Witness.Sharp
import AllLive.Witness.WiderFive
import AllLive.Witness.WiderFour
import AllLive.Witness.WiderSum
/-! # The cost of a release at the stock row for 3 of 5, for each number of honest parties -/
noncomputable section
namespace AllLive.Witness
open Finset MeasureTheory MomentMatching
open scoped ENNReal
variable {g r : ℕ}
set_option exponentiation.threshold 500
attribute [local irreducible] squares0

theorem damp_le (hr : r ≤ g) : 0 ≤ stock3of5.γ * r / g ∧ stock3of5.γ * r / g ≤ 0.97101 := by
  have a := γ_near
  refine ⟨by have := a.1; positivity, ?_⟩
  rw [mul_div_assoc]
  exact (mul_le_of_le_one_right a.1 (div_le_one_of_le₀ (by exact_mod_cast hr) (by positivity))).trans a.2
theorem N_wide (hr : r ≤ g) {q c : ℚ} (c0 : 0 ≤ c) (hq : stock3of5.γ * r / g ≤ q)
    (h : horner q squaresQ + q ^ 270 * 1.037e-5 ≤ c ^ 2) : sharpN stock3of5.γ g stock3of5.B rule0 r ≤ .ofReal c := by
  obtain ⟨d0, d1⟩ := damp_le hr
  have q0 : (0 : ℝ) ≤ q := d0.trans hq
  refine n2_Tr_le_head (Real.sqrt_nonneg _) ((Real.sqrt_lt' one_pos).2 (by linarith)) measurable_δf (memLp_δf plain0) 270
    (by exact_mod_cast c0) ((Real.sq_sqrt d0).symm ▸ hq) norm_sq_le (le_trans (add_le_add_left ?_ _) (by simpa using (Rat.cast_le (K := ℝ)).2 h))
  rw [horner_getD, squaresQ, List.length_cons, List.length_map, squares0_length]; push_cast
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (pow_nonneg q0 _)
  cases i with
  | zero => simp [coefH_δf plain0]
  | succ i =>
    have hi : i < squares0.length := by rw [squares0_length]; have := mem_range.1 hi; omega
    refine (coef_sq_le (squares0_length ▸ hi)).trans_eq ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
theorem D_wide (hr : r ≤ g) : sharpD stock3of5.γ g stock3of5.B rule0 env0 r ≤ .ofReal (2.06 * 1.4e-14) := by
  obtain ⟨d0, d1⟩ := damp_le hr
  have p0 : 0 < stock3of5.p := by linarith [plain0.half]
  have b (u : ℝ) : ‖gap stock3of5 plain0.window u‖ ≤ 8 := by
    rw [Real.norm_of_nonneg (gap_nonneg p0 u)]
    exact (gap_le plain0 u).trans (Set.indicator_le_self' (fun _ _ => by norm_num) u)
  refine n2_Tr_le_weight (Real.sqrt_nonneg _) ((Real.sqrt_lt' one_pos).2 (by linarith)) measurable_gap
    (MemLp.of_bound measurable_gap.aestronglyMeasurable 8 (ae_of_all _ b)) (gap_nonneg p0) (by norm_num) ?_ gap_weighted.1 gap_weighted.2
  rw [Real.sq_sqrt d0]
  have l := pow_le_pow_left₀ d0 d1 2
  rw [inv_le_comm₀ (Real.sqrt_pos.2 (by linarith)) (by positivity)]
  exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) (sub_le_sub_left l 1))
/-- The bound on `N_r` from the three computed sums, by the size of `r / g`. -/
def normAt (g r : ℕ) : ℝ := if 3 * r ≤ g then 2.95e-13 else if 3 * r ≤ 2 * g then 1e-7 else 6.5e-5
theorem normAt_nonneg : 0 ≤ normAt g r := by unfold normAt; split_ifs <;> norm_num
theorem N_le_normAt (hr : r ≤ g) : sharpN stock3of5.γ g stock3of5.B rule0 r ≤ .ofReal (normAt g r) := by
  have a := γ_near
  have key {x : ℝ} (x0 : 0 ≤ x) (h : (r : ℝ) ≤ x * g) : stock3of5.γ * r / g ≤ 0.97101 * x := by
    rw [mul_div_assoc]; exact mul_le_mul a.2 (div_le_of_le_mul₀ (by positivity) x0 h) (by positivity) (by norm_num)
  unfold normAt; split_ifs with c c'
  · have := key (x := 1 / 3) (by norm_num) (by have := (Nat.cast_le (α := ℝ)).2 c; push_cast at this; linarith)
    simpa using N_wide hr (by norm_num) (by push_cast; linarith) heads_le.1
  · have := key (x := 2 / 3) (by norm_num) (by have := (Nat.cast_le (α := ℝ)).2 c'; push_cast at this; linarith)
    simpa using N_wide hr (by norm_num) (by push_cast; linarith) heads_le.2.1
  · simpa using N_wide hr (by norm_num) (by push_cast; linarith [(damp_le hr).2]) heads_le.2.2
theorem L_wide {L : ℝ} (h : ∑ r ∈ Icc 1 g, (g.choose r : ℝ) * normAt g r ^ r ≤ L) : sharpL stock3of5.γ g stock3of5.B rule0 ≤ .ofReal L := by
  refine (sum_le_sum fun r hr => mul_le_mul_right (pow_le_pow_left' (N_le_normAt (mem_Icc.1 hr).2) r) _).trans ?_
  have n (r : ℕ) : 0 ≤ normAt g r := normAt_nonneg
  simp only [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (n _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (n r) _)]
  exact ENNReal.ofReal_le_ofReal h
theorem LD_wide {D : ℝ} (h : 2 * ∑ r ∈ Icc 1 g, (g.choose r : ℝ) * ((normAt g r + 2.06 * 1.4e-14) ^ r - normAt g r ^ r) ≤ D) :
    sharpLD stock3of5.γ g stock3of5.B rule0 env0 ≤ .ofReal D := by
  have n (r : ℕ) : 0 ≤ normAt g r := normAt_nonneg
  refine (mul_le_mul_right (sum_le_sum fun r hr => mul_le_mul_right
    (pow_gap_le (n r) (by norm_num) (N_le_normAt (mem_Icc.1 hr).2) (D_wide (mem_Icc.1 hr).2) r) _) _).trans ?_
  simp only [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.2 (pow_le_pow_left₀ (n r) (by linarith) r)), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h
theorem exp_le_pow {x : ℝ} {n : ℕ} (h : n ≤ x) : Real.exp (-x) ≤ 0.36788 ^ n :=
  (Real.exp_le_exp.2 (show -x ≤ n * -1 by linarith)).trans (by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_neg_one_lt_d9]) n)
theorem exp_small {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : Real.exp (128 * x) ≤ (1 + x + x ^ 2) ^ 128 := by
  have a := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := x) (by rwa [abs_of_nonneg x0]))).2
  rw [show (128 : ℝ) = (128 : ℕ) by norm_num, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 128
theorem figures_of_xi {X : XiData} {L D : ℝ} (ok : XiOK g stock3of5.B rule0 env0 X) (L0 : 0 ≤ L) (D0' : 0 ≤ D) (s : L + D ≤ 1)
    (hL : sharpL stock3of5.γ g stock3of5.B rule0 ≤ .ofReal L) (hD : sharpLD stock3of5.γ g stock3of5.B rule0 env0 ≤ .ofReal D)
    (x : Xi stock3of5.γ g εs 128 stock3of5.B rule0 env0 X ≤ .ofReal (1 / 2 ^ 59)) :
    ∃ F : Figures stock3of5 g 128, F.release ≤ 1 / 2 ^ 59 ∧ F.bit ≤ 1 / 2 ^ 78 := by
  refine ⟨⟨rule0, env0, X, rfl, ⟨by linarith [plain0.half], by linarith [rateNear.2]⟩, D0_sharp.2.trans (by norm_num), ?_,
    ok, ne_top_of_le_ne_top ENNReal.ofReal_ne_top x⟩, ENNReal.toReal_le_of_le_ofReal (by positivity) x, bit_le⟩
  refine (add_le_add hL ((ENNReal.half_le_self).trans hD)).trans ?_
  rwa [← ENNReal.ofReal_add L0 D0', ENNReal.ofReal_le_one]
theorem fits_four : Fits 4 smooths4 := ⟨rfl, fun
  | 0, _ => ⟨smooth41_ok, by norm_num [smooths4, smooth41]⟩ | 1, _ => ⟨smooth42_ok, by norm_num [smooths4, smooth42]⟩
  | 2, _ => ⟨smooth43_ok, by norm_num [smooths4, smooth43]⟩⟩
theorem fits_five : Fits 5 smooths5 := ⟨rfl, fun
  | 0, _ => ⟨smooth51_ok, by norm_num [smooths5, smooth51]⟩ | 1, _ => ⟨smooth52_ok, by norm_num [smooths5, smooth52]⟩
  | 2, _ => ⟨smooth53_ok, by norm_num [smooths5, smooth53]⟩ | 3, _ => ⟨smooth54_ok, by norm_num [smooths5, smooth54]⟩⟩
theorem sharp_four : ∃ F : Figures stock3of5 4 128, F.release ≤ 1 / 2 ^ 59 ∧ F.bit ≤ 1 / 2 ^ 78 := by
  have hL := L_wide (g := 4) (L := 2.34e-12) (by simp only [show Icc 1 4 = {1, 2, 3, 4} from rfl]; norm_num [normAt, Nat.choose])
  have hD := LD_wide (g := 4) (D := 2.4e-13) (by simp only [show Icc 1 4 = {1, 2, 3, 4} from rfl]; norm_num [normAt, Nat.choose])
  have he := l1_wide (g := 4) (e := 5.7e-14) (by norm_num) (by norm_num)
  refine figures_of_xi (fits_four.ok (k := 106) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) hL hD ?_
  refine (xi_le (E := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) hL hD he
    (fits_four.level level4 (by norm_num)) ((exp_small (by norm_num) (by norm_num)).trans (by norm_num))
    (gg_wide (T := 0.1125) (d := 0.1126) (by norm_num) (by norm_num) he (by norm_num) (by norm_num) (by norm_num))
    (tails_wide (a := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (exp_le_pow (n := 56) (by norm_num)))).trans
    (ENNReal.ofReal_le_ofReal (by norm_num))
theorem sharp_five : ∃ F : Figures stock3of5 5 128, F.release ≤ 1 / 2 ^ 59 ∧ F.bit ≤ 1 / 2 ^ 78 := by
  have hL := L_wide (g := 5) (L := 1.6e-12) (by simp only [show Icc 1 5 = {1, 2, 3, 4, 5} from rfl]; norm_num [normAt, Nat.choose])
  have hD := LD_wide (g := 5) (D := 3e-13) (by simp only [show Icc 1 5 = {1, 2, 3, 4, 5} from rfl]; norm_num [normAt, Nat.choose])
  have he := l1_wide (g := 5) (e := 7.1e-14) (by norm_num) (by norm_num)
  refine figures_of_xi (fits_five.ok (k := 100) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) hL hD ?_
  refine (xi_le (E := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) hL hD he
    (fits_five.level level5 (by norm_num)) ((exp_small (by norm_num) (by norm_num)).trans (by norm_num))
    (gg_wide (T := 0.1425) (d := 0.1426) (by norm_num) (by norm_num) he (by norm_num) (by norm_num) (by norm_num))
    (tails_wide (a := 2.2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (exp_le_pow (n := 62) (by norm_num)))).trans
    (ENNReal.ofReal_le_ofReal (by norm_num))
theorem sharpCosts : SharpCosts := by
  intro g h3 h5
  interval_cases g
  exacts [sharp_costs, sharp_four, sharp_five]
end AllLive.Witness
