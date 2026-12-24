import Common.Smoothing.Proof.Image
/-! # Three more bounds on Gaussian sums over ideals -/
namespace RimeCapped.Rows
open Real Finset Common Common.Smoothing

instance : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩

theorem root_mul_rev (k : Fin 256) : root k * root k.rev = 1 := by
  have e : 2 * (k : ℕ) + 1 + (2 * (k.rev : ℕ) + 1) = 256 * 2 := by rw [Fin.val_rev]; omega
  rw [root, root, ← pow_add, e, pow_mul, zeta_pow_256]; norm_num

/-- The powers of one root vanish in each slot but the inverse one. -/
theorem powers_mem {J : Finset (Fin 256)} {k : Fin 256} (hk : k ∉ J.image Fin.rev) :
    (fun i : Fin 256 => root k ^ (i : ℕ)) ∈ IJ J := by
  intro j hj
  have ne : root k * root j ≠ 1 := fun h => hk (mem_image.2 ⟨j, hj, by
    have h0 : root k ≠ 0 := left_ne_zero_of_mul_eq_one h
    rw [root_injective (mul_left_cancel₀ h0 (h.trans (root_mul_rev k).symm)), Fin.rev_rev]⟩)
  have one : (root k * root j) ^ 256 = 1 := by rw [mul_pow, root_pow, root_pow]; norm_num
  have := mul_geom_sum (root k * root j) 256
  rw [one, sub_self, mul_eq_zero, sub_eq_zero, or_iff_right ne, ← Fin.sum_univ_eq_sum_range fun i => (root k * root j) ^ i] at this
  simpa only [mul_pow] using this

/-- The sum over an ideal, read on the dual lattice. -/
theorem SJ_le_dual {v : ℝ} (hv : 0 < v) (J : Finset (Fin 256)) :
    SJ (th (dualVar v)) J ≤ (q : ℝ) ^ (256 - #J) / (2 * π * v) ^ 128 * SJ (th v) (J.image Fin.rev)ᶜ := by
  classical
  have hp : 0 < 2 * π * v := by positivity
  rw [SJ, subSum_zero (dualVar_pos hv), SJ_eq, sum_filter, mul_sum]
  refine sum_le_sum fun b _ => ?_
  have t0 : 0 ≤ ∏ i, th v (b i) := prod_nonneg fun _ _ => th_nonneg _ _
  unfold orthW
  split_ifs with h1 h2 h2
  · have c := card_IJ J
    have e : ∏ i, coef (dualVar v) (b i) = (∏ i, th v (b i)) / (2 * π * v) ^ 128 := by
      simp only [coef, dualVar_dualVar hv, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
      rw [show √(2 * π * v) ^ 256 = (√(2 * π * v) ^ 2) ^ 128 by rw [← pow_mul], sq_sqrt hp.le]
    rw [e, ← Nat.cast_pow, ← c]
    refine le_of_eq ?_
    rw [div_mul_comm]
  · refine absurd (mem_IJ.2 fun k hk => ?_) h2
    have := h1 _ (powers_mem (mem_compl.1 hk))
    simpa only [slots, mul_comm] using this
  · rw [mul_zero]; positivity
  · rw [mul_zero, mul_zero]

theorem card_dual (J : Finset (Fin 256)) : #(J.image Fin.rev)ᶜ = 256 - #J := by
  rw [card_compl, card_image_of_injective _ Fin.rev_injective, Fintype.card_fin]

/-- More slots give a smaller ideal. -/
theorem SJ_anti (u : ℝ) {J J' : Finset (Fin 256)} (h : J ⊆ J') : SJ (th u) J' ≤ SJ (th u) J := by
  classical
  rw [SJ_eq, SJ_eq]
  exact sum_flt_le (fun x : Rq => x ∈ IJ J') (fun x : Rq => x ∈ IJ J) id _ _ (fun _ _ _ _ e => e)
    (fun x hx => mem_IJ.2 fun j hj => mem_IJ.1 hx j (h hj)) (fun _ => prod_nonneg fun _ _ => th_nonneg _ _) fun _ _ => le_rfl

/-- Banaszczyk's bound at the scale 2. -/
theorem SJ_le_short {u U : ℝ} (hu : 0 < u) (hU : u ≤ U) {r j k : ℕ} (hr : r ^ 256 ≤ q ^ (2 * j)) (hk : 1 ≤ k)
    (h : (128 + k) * 0.7 * (4 * U) ≤ r) {J : Finset (Fin 256)} (hJ : j ≤ #J) : SJ (th u) J ≤ 1 + 2 / 2 ^ k := by
  have h1 : (r : ℝ) ^ 256 ≤ (q : ℝ) ^ (2 * #J) := by
    exact_mod_cast hr.trans (Nat.pow_le_pow_right (by norm_num [q]) (by omega))
  have h2 := SJ_le_ii hu one_le_two (Nat.cast_nonneg r) J h1
  have h3 : exp (-(r * (1 - 1 / 2) / (2 * u))) ≤ 1 / 2 ^ (128 + k) := by
    have a : ((128 + k : ℕ) : ℝ) * log 2 ≤ r * (1 - 1 / 2) / (2 * u) := by
      have l := log_two_lt_d9
      have k0 : (0 : ℝ) ≤ 128 + k := by positivity
      rw [le_div_iff₀ (by positivity)]
      push_cast
      have : (128 + k : ℝ) * log 2 * (2 * u) ≤ (128 + k) * 0.7 * (2 * U) := by gcongr; linarith
      linarith
    rw [exp_neg, one_div (2 ^ (128 + k) : ℝ)]
    refine inv_anti₀ (by positivity) (le_trans (le_of_eq ?_) (exp_le_exp.2 a))
    rw [exp_nat_mul, exp_log two_pos]
  have h4 : (2 : ℝ) ^ 128 * exp (-(r * (1 - 1 / 2) / (2 * u))) ≤ 1 / 2 ^ k := by
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    rw [pow_add]; field_simp
  have h5 : (1 : ℝ) / 2 ^ k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two (by omega))
  have s := one_le_SJ hu J
  have h6 := h2.trans (mul_le_mul_of_nonneg_right h4 (by linarith))
  have p : (0 : ℝ) < 1 / 2 ^ k := by positivity
  rw [show (2 : ℝ) / 2 ^ k = 2 * (1 / 2 ^ k) by ring]
  generalize (1 : ℝ) / 2 ^ k = y at *
  nlinarith

theorem pow_sub_one_le {x y : ℝ} {n : ℕ} (h1 : 0 ≤ x) (h : x ≤ 1 + y) (y0 : 0 ≤ y) (hn : n * y ≤ 1) : x ^ n - 1 ≤ 2 * (n * y) := by
  have a : x ^ n ≤ exp (n * y) := by
    rw [exp_nat_mul]; exact pow_le_pow_left₀ h1 (h.trans (by linarith [add_one_le_exp y])) n
  have p : 0 ≤ n * y := by positivity
  have b := (abs_le.1 (abs_exp_sub_one_le (x := n * y) (by rwa [abs_of_nonneg p]))).2
  rw [abs_of_nonneg p] at b
  linarith

theorem eps_le_pow {u : ℝ} {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 19 * u) : eps u ≤ 4 / 2 ^ k := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hu0 : 0 < u := by linarith
  refine (eps_le hu0).trans ?_
  have a : exp (-(2 * π ^ 2 * u)) ≤ 1 / 2 ^ k := by
    have l := log_two_lt_d9
    have p := pi_gt_d2
    have p2 : 9.5 ≤ π ^ 2 := by nlinarith
    have b : (k : ℝ) * log 2 ≤ 2 * π ^ 2 * u := by nlinarith
    rw [exp_neg, one_div]
    refine inv_anti₀ (by positivity) (le_trans (le_of_eq ?_) (exp_le_exp.2 b))
    rw [exp_nat_mul, exp_log two_pos]
  have h5 : (1 : ℝ) / 2 ^ k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two (by omega))
  have e := exp_pos (-(2 * π ^ 2 * u))
  rw [show (4 : ℝ) / 2 ^ k = 4 * (1 / 2 ^ k) by ring, div_le_iff₀ (by linarith)]
  generalize (1 : ℝ) / 2 ^ k = y at *
  nlinarith
end RimeCapped.Rows
