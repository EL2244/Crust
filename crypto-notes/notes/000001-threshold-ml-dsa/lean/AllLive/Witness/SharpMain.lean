import AllLive.Witness.SharpGap
import AllLive.Witness.SharpHeads
/-! # The main terms at the stock row for 3 of 5 -/
namespace AllLive.Witness
open Finset MeasureTheory MomentMatching
open scoped ENNReal
set_option exponentiation.threshold 500

theorem squares_length : ∀ k d l, (squares k d l).length = l.length
  | _, _, [] => rfl
  | k, d, b :: l => by simp [squares, force_eq, squares_length]
theorem squares0_length : squares0.length = 269 := by rw [squares0, squares_length, sizes, force_eq, force_eq, runL_length]
attribute [local irreducible] squares0
theorem horner_getD (x : ℚ) (l : List ℚ) : horner x l = ∑ i ∈ range l.length, x ^ i * l.getD i 0 := by
  rw [← horner_range]; congr 1
  exact List.ext_getElem (by simp) fun i h _ => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
theorem norm_sq_le : ∫ x, δf stock3of5.B rule0 x ^ 2 ∂γ1 ≤ 1.037e-5 := by
  have h := (table_bounds ok_stock3of5).2
  have p := rateNear.1
  have i := (memLp_δf plain0).integrable_sq
  have := ENNReal.rpow_le_rpow h (z := 2) (by norm_num)
  rw [n2, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ← ofReal_integral_eq_lintegral_ofReal i
    (ae_of_all _ fun _ => sq_nonneg _), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.rpow_two] at this
  refine this.trans ?_
  rw [div_pow, div_le_iff₀ (by positivity)]; push_cast; nlinarith
theorem γ_near : 0 ≤ stock3of5.γ ∧ stock3of5.γ ≤ 0.97101 := by norm_num [Row.γ, V₀, stock3of5]
theorem damp_sq (k : ℕ) : √(stock3of5.γ * k / (3 : ℕ)) ^ 2 = stock3of5.γ * k / 3 :=
  Real.sq_sqrt (div_nonneg (mul_nonneg γ_near.1 (Nat.cast_nonneg k)) (by norm_num))
theorem damp_lt {k : ℕ} (hk : k ≤ 3) : √(stock3of5.γ * k / (3 : ℕ)) < 1 := by
  have : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  rw [Real.sqrt_lt' one_pos]; push_cast; nlinarith [γ_near.1, γ_near.2]
theorem getD_scaled (l : List ℕ) (i : ℕ) :
    (((0 :: l.map fun x : ℕ => (x : ℚ) / 2 ^ 200).getD (i + 1) 0 : ℚ) : ℝ) = (l.getD i 0 : ℕ) / 2 ^ 200 := by
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp
theorem N_le {k : ℕ} (hk : k ≤ 3) {q c : ℚ} (c0 : 0 ≤ c) (hq : stock3of5.γ * k / 3 ≤ q)
    (h : horner q squaresQ + q ^ 270 * 1.037e-5 ≤ c ^ 2) : sharpN stock3of5.γ 3 stock3of5.B rule0 k ≤ .ofReal c := by
  have q0 : (0 : ℝ) ≤ q := (damp_sq k ▸ sq_nonneg _ : (0 : ℝ) ≤ stock3of5.γ * k / 3).trans hq
  refine n2_Tr_le_head (Real.sqrt_nonneg _) (damp_lt hk) measurable_δf (memLp_δf plain0) 270 (by exact_mod_cast c0)
    (damp_sq k ▸ hq) norm_sq_le (le_trans (add_le_add_left ?_ _) (by simpa using (Rat.cast_le (K := ℝ)).2 h))
  rw [horner_getD, squaresQ, List.length_cons, List.length_map, squares0_length]; push_cast
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (pow_nonneg q0 _)
  cases i with
  | zero => rw [List.getD_cons_zero]; simp [coefH_δf plain0]
  | succ i => exact (coef_sq_le (by have := mem_range.1 hi; omega)).trans_eq (getD_scaled _ i).symm
theorem D_le {k : ℕ} (hk : k ≤ 3) {κ : ℝ} (κ0 : 0 ≤ κ) (h : 1 ≤ κ ^ 4 * (1 - (0.97101 * k / 3) ^ 2)) :
    sharpD stock3of5.γ 3 stock3of5.B rule0 env0 k ≤ .ofReal (κ * 1.4e-14) := by
  have p0 : 0 < stock3of5.p := by linarith [plain0.half]
  have b (u : ℝ) : ‖gap stock3of5 plain0.window u‖ ≤ 8 := by
    rw [Real.norm_of_nonneg (gap_nonneg p0 u)]
    exact (gap_le plain0 u).trans (Set.indicator_le_self' (fun _ _ => by norm_num) u)
  refine n2_Tr_le_weight (Real.sqrt_nonneg _) (damp_lt hk) measurable_gap (MemLp.of_bound measurable_gap.aestronglyMeasurable 8 (ae_of_all _ b))
    (gap_nonneg p0) κ0 ?_ gap_weighted.1 gap_weighted.2
  rw [damp_sq]
  have l : (stock3of5.γ * k / 3) ^ 2 ≤ (0.97101 * k / 3) ^ 2 :=
    pow_le_pow_left₀ (by have := γ_near.1; positivity) (by gcongr; exact γ_near.2) 2
  have k0 : 0 < κ := κ0.lt_of_ne fun z => by rw [← z] at h; norm_num at h
  rw [inv_le_comm₀ (Real.sqrt_pos.2 (by nlinarith [pow_pos k0 4])) (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [inv_pow, ← pow_mul, inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith [pow_pos k0 4]
theorem pow_gap_le {N d : ℝ≥0∞} {n e : ℝ} (n0 : 0 ≤ n) (e0 : 0 ≤ e) (hN : N ≤ .ofReal n) (hd : d ≤ .ofReal e) (k : ℕ) :
    (N + d) ^ k - N ^ k ≤ .ofReal ((n + e) ^ k - n ^ k) := by
  lift N to NNReal using ne_top_of_le_ne_top ENNReal.ofReal_ne_top hN
  lift d to NNReal using ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd
  have a : (N : ℝ) ≤ n := by simpa [ENNReal.le_ofReal_iff_toReal_le, n0] using hN
  have b : (d : ℝ) ≤ e := by simpa [ENNReal.le_ofReal_iff_toReal_le, e0] using hd
  have : ((N : ℝ) + d) ^ k - N ^ k ≤ (n + e) ^ k - n ^ k := by
    rw [← Commute.mul_geom_sum₂ (.all _ _), ← Commute.mul_geom_sum₂ (.all (n + e) n), add_sub_cancel_left, add_sub_cancel_left]
    gcongr
  rw [tsub_le_iff_right, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := d), ← ENNReal.ofReal_add N.coe_nonneg d.coe_nonneg,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow N.coe_nonneg,
    ← ENNReal.ofReal_add (sub_nonneg.2 (pow_le_pow_left₀ n0 (by linarith) k)) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
theorem N_three : sharpN stock3of5.γ 3 stock3of5.B rule0 1 ≤ .ofReal 2.95e-13 ∧ sharpN stock3of5.γ 3 stock3of5.B rule0 2 ≤ .ofReal 1e-7 ∧
    sharpN stock3of5.γ 3 stock3of5.B rule0 3 ≤ .ofReal 6.5e-5 := by
  have g := γ_near.2
  exact ⟨by simpa using N_le (k := 1) (by norm_num) (by norm_num) (by push_cast; linarith) heads_le.1,
    by simpa using N_le (k := 2) (by norm_num) (by norm_num) (by push_cast; linarith) heads_le.2.1,
    by simpa using N_le (k := 3) (by norm_num) (by norm_num) (by push_cast; linarith) heads_le.2.2⟩
theorem sum_three (f : ℕ → ℝ≥0∞) : ∑ r ∈ Icc 1 3, ((3 : ℕ).choose r : ℝ≥0∞) * f r = .ofReal 3 * f 1 + .ofReal 3 * f 2 + f 3 := by
  rw [show Icc 1 3 = {1, 2, 3} from rfl, sum_insert (by decide), sum_pair (by decide)]; simp [add_assoc, Nat.choose]
theorem L_le : sharpL stock3of5.γ 3 stock3of5.B rule0 ≤ .ofReal 1.2e-12 := by
  obtain ⟨a, b, c⟩ := N_three
  rw [sharpL, sum_three fun r => sharpN _ 3 _ rule0 r ^ r]
  calc _ ≤ ENNReal.ofReal 3 * .ofReal 2.95e-13 ^ 1 + .ofReal 3 * .ofReal 1e-7 ^ 2 + .ofReal 6.5e-5 ^ 3 := by gcongr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem LD_le : sharpLD stock3of5.γ 3 stock3of5.B rule0 env0 ≤ .ofReal 1e-13 := by
  obtain ⟨a, b, c⟩ := N_three
  have a' := pow_gap_le (by norm_num) (by norm_num) a (D_le (k := 1) (κ := 1.03) (by norm_num) (by norm_num) (by norm_num)) 1
  have b' := pow_gap_le (by norm_num) (by norm_num) b (D_le (k := 2) (κ := 1.15) (by norm_num) (by norm_num) (by norm_num)) 2
  have c' := pow_gap_le (by norm_num) (by norm_num) c (D_le (k := 3) (κ := 2.06) (by norm_num) (by norm_num) (by norm_num)) 3
  rw [sharpLD, sum_three fun r => (sharpN _ 3 _ rule0 r + sharpD _ 3 _ rule0 env0 r) ^ r - sharpN _ 3 _ rule0 r ^ r]
  refine (mul_le_mul_right (add_le_add (add_le_add (mul_le_mul_right a' _) (mul_le_mul_right b' _)) c') _).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem bit_le : fF 128 (1 / stock3of5.p) (D0 stock3of5.B rule0 env0) εs ≤ 1 / 2 ^ 78 := by
  obtain ⟨d0, d1⟩ := D0_sharp; obtain ⟨p0, p1⟩ := rateNear
  have e : 0 ≤ εs ∧ εs ≤ 1e-30 := by unfold εs; norm_num
  have M : 0.61 ≤ 1 / stock3of5.p - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]; linarith
  have m : max 1 (1 / (1 / stock3of5.p - 1)) ≤ 2 := max_le (by norm_num) (by rw [div_le_iff₀ (by linarith)]; linarith)
  unfold fF
  set y := D0 stock3of5.B rule0 env0 + 3 * εs
  have ⟨y0, y1⟩ : 0 ≤ y ∧ y ≤ 1.41e-14 := ⟨by simp only [y]; linarith, by simp only [y]; linarith⟩
  have x1 : 128 * (y * max 1 (1 / (1 / stock3of5.p - 1))) ≤ 0.001 := by nlinarith [le_max_left 1 (1 / (1 / stock3of5.p - 1))]
  have x2 : Real.exp (128 * (y * max 1 (1 / (1 / stock3of5.p - 1)))) ≤ 1.002 := (Real.exp_le_exp.2 x1).trans (by
    have := (abs_le.1 (Real.abs_exp_sub_one_le (x := 0.001) (by norm_num [abs_of_pos]))).2
    norm_num [abs_of_pos] at this ⊢; linarith)
  calc _ ≤ (128 : ℝ) ^ 2 * 1.002 * 1.41e-14 ^ 2 / (2 * 0.61) := by gcongr
    _ ≤ _ := by norm_num
/-- The sharp bounds, from the two parts on the tails. -/
theorem sharp_of (tails : TailsOk) (sum : SumOk) : ∃ F : Figures stock3of5 3 128, F.release ≤ 1 / 2 ^ 59 ∧ F.bit ≤ 1 / 2 ^ 78 := by
  have x := sum D0_sharp.2 L_le LD_le
  refine ⟨⟨rule0, env0, sharpX, rfl, ⟨by linarith [plain0.half], by linarith [rateNear.2]⟩, D0_sharp.2.trans (by norm_num), ?_,
    tails rateNear, ne_top_of_le_ne_top ENNReal.ofReal_ne_top x⟩, ENNReal.toReal_le_of_le_ofReal (by positivity) x, bit_le⟩
  refine (add_le_add L_le ((ENNReal.half_le_self).trans LD_le)).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_le_one]; norm_num
end AllLive.Witness
