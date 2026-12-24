import Common.LowBits.Proof.Plan
/-! # The number of hints is no larger than a Poisson variable

If the odds of a hint sum to at most `O`, the weights `W m` of patterns with `m` hints have `(m + 1) W (m + 1) ≤ O W m`.
So they fall at least as fast as `O^m / m!`, and patterns with at most 55 hints keep at least the Poisson share. -/
noncomputable section
namespace Common.LowBits.Poisson
open Classical Finset Function
open scoped BigOperators

theorem share {W : ℕ → ℝ} (step : ∀ m, ((m + 1 : ℕ) : ℝ) * W (m + 1) ≤ 343 / 5 * W m) (h55 : 0 ≤ W 55) (M : ℕ) :
    0.05 * ∑ m ∈ range (56 + M), W m ≤ ∑ m ∈ range 56, W m := by
  set p : ℕ → ℝ := fun m => (343 / 5) ^ m / m.factorial with hp
  have p0 (m : ℕ) : 0 < p m := by positivity
  have anti : Antitone fun m => W m / p m := antitone_nat_of_succ_le fun m => by
    have e : p (m + 1) = 343 / 5 * p m / ((m + 1 : ℕ) : ℝ) := by
      simp only [hp, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp
    have m0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [e, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (p0 m)]
    nlinarith [mul_le_mul_of_nonneg_right (step m) (p0 m).le]
  set r := W 55 / p 55 with hr
  have r0 : 0 ≤ r := div_nonneg h55 (p0 _).le
  have low : r * ∑ m ∈ range 56, p m ≤ ∑ m ∈ range 56, W m := by
    rw [mul_sum]
    exact sum_le_sum fun m hm => (le_div_iff₀ (p0 m)).1 (anti (Nat.lt_succ_iff.1 (mem_range.1 hm)))
  have high : ∑ m ∈ range M, W (56 + m) ≤ r * ∑ m ∈ range M, p (56 + m) := by
    rw [mul_sum]
    exact sum_le_sum fun m _ => (div_le_iff₀ (p0 _)).1 (anti (by omega : 55 ≤ 56 + m))
  have all : ∑ m ∈ range 56, p m + ∑ m ∈ range M, p (56 + m) ≤ Real.exp (343 / 5) := by
    rw [← sum_range_add]
    exact Real.sum_le_exp_of_nonneg (by norm_num) _
  have top : Real.exp (343 / 5) ≤ 2.7182818286 ^ 69 / 1.48 := by
    have e : Real.exp (343 / 5) * Real.exp 0.4 = Real.exp 1 ^ 69 := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      norm_num
    have := Real.quadratic_le_exp_of_nonneg (x := 0.4) (by norm_num)
    have up : Real.exp 1 ^ 69 ≤ 2.7182818286 ^ 69 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [Real.exp_pos (343 / 5)]
  have num : 0.05 * (2.7182818286 ^ 69 / 1.48) ≤ ∑ m ∈ range 56, p m := by
    simp only [hp, sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  rw [sum_range_add]
  have : r * (0.05 * (∑ m ∈ range 56, p m + ∑ m ∈ range M, p (56 + m))) ≤ r * ∑ m ∈ range 56, p m :=
    mul_le_mul_of_nonneg_left (by linarith) r0
  rw [mul_left_comm, mul_add r] at this
  generalize r * ∑ m ∈ range 56, p m = A at *
  generalize r * ∑ m ∈ range M, p (56 + m) = B at *
  norm_num at *
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem card_clear {b : ι → Bool} {k : ι} (hk : b k = true) : #{i | update b k false i} + 1 = #{i | b i} := by
  have : ({i | update b k false i} : Finset ι) = ({i | b i} : Finset ι).erase k := by
    ext i
    by_cases h : i = k <;> simp [h]
  rw [this, card_erase_add_one (by simpa using hk)]

/-- The weight of the pattern `b`. -/
def weigh (n h : ι → ℝ) (b : ι → Bool) : ℝ := ∏ k, if b k then h k else n k

theorem step {n h : ι → ℝ} {O : ℝ} (n0 : ∀ k, 0 < n k) (h0 : ∀ k, 0 ≤ h k) (odds : ∑ k, h k / n k ≤ O) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * ∑ b : ι → Bool with #{k | b k} = m + 1, weigh n h b ≤
      O * ∑ b : ι → Bool with #{k | b k} = m, weigh n h b := by
  have w0 (b : ι → Bool) : 0 ≤ weigh n h b := prod_nonneg fun k _ => by split_ifs; exacts [h0 k, (n0 k).le]
  set S : Finset (ι → Bool) := {b | #{k | b k} = m + 1} with hS
  set T := ∑ b : ι → Bool with #{k | b k} = m, weigh n h b with hT
  have one (k : ι) : ∑ b ∈ S with b k = true, weigh n h b ≤ h k / n k * T := by
    have e : ∀ b ∈ S.filter (· k = true), weigh n h b = h k / n k * weigh n h (update b k false) := by
      intro b hb
      have hk := (mem_filter.1 hb).2
      have same : ∏ i ∈ univ.erase k, (if update b k false i then h i else n i) =
          ∏ i ∈ univ.erase k, (if b i then h i else n i) :=
        prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
      rw [weigh, weigh, ← mul_prod_erase _ _ (mem_univ k), ← mul_prod_erase _ _ (mem_univ k), same, if_pos hk,
        update_self, if_neg Bool.false_ne_true, ← mul_assoc, div_mul_cancel₀ _ (n0 k).ne']
    have inj : Set.InjOn (fun b : ι → Bool => update b k false) (S.filter (· k = true)) :=
      fun b hb b' hb' e => funext fun i => by
        by_cases hi : i = k
        · rw [hi, (mem_filter.1 hb).2, (mem_filter.1 hb').2]
        · simpa [hi] using congrFun e i
    rw [sum_congr rfl e, ← mul_sum, ← sum_image (f := weigh n h) inj]
    refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun b hb => ?_)
      fun b _ _ => w0 b) (div_nonneg (h0 k) (n0 k).le)
    obtain ⟨hb, hk⟩ := mem_filter.1 hb
    have := card_clear hk
    have := (mem_filter.1 hb).2
    exact mem_filter.2 ⟨mem_univ _, by omega⟩
  have e1 : ∑ b ∈ S, ((m + 1 : ℕ) : ℝ) * weigh n h b = ∑ k, ∑ b ∈ S with b k = true, weigh n h b := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    rw [← sum_filter, sum_const, (mem_filter.1 hb).2, nsmul_eq_mul]
  rw [mul_sum, e1]
  refine (sum_le_sum fun k _ => one k).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right odds (sum_nonneg fun b _ => w0 b)

/-- The weight of the patterns with `m` hints. -/
def level (n h : ι → ℝ) (m : ℕ) : ℝ := ∑ b : ι → Bool with #{k | b k} = m, weigh n h b
theorem sum_level (n h : ι → ℝ) (M : ℕ) :
    ∑ m ∈ range M, level n h m = ∑ b : ι → Bool with #{k | b k} < M, weigh n h b := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun b : ι → Bool => #{k | b k} < M) (t := range M)
    (g := fun b => #{k | b k}) fun b hb => mem_range.2 (mem_filter.1 hb).2]
  refine sum_congr rfl fun m hm => sum_congr (Finset.ext fun b => ?_) fun _ _ => rfl
  have := mem_range.1 hm
  simp only [mem_filter, mem_univ, true_and]
  omega
theorem sum_weigh (n h : ι → ℝ) : ∑ b : ι → Bool, weigh n h b = ∏ k, (n k + h k) := by
  have := prod_univ_sum (fun _ : ι => (univ : Finset Bool)) fun k b => if b then h k else n k
  rw [Fintype.piFinset_univ] at this
  refine this.symm.trans (prod_congr rfl fun k _ => ?_)
  rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true, add_comm]

/-- Patterns with at most 55 hints hold a twentieth of the weight. -/
theorem few_hints {n h : ι → ℝ} (n0 : ∀ k, 0 < n k) (h0 : ∀ k, 0 ≤ h k) (odds : ∑ k, h k / n k ≤ 343 / 5) :
    0.05 * ∏ k, (n k + h k) ≤ ∑ b : ι → Bool with #{k | b k} ≤ 55, weigh n h b := by
  have w0 (b : ι → Bool) : 0 ≤ weigh n h b := prod_nonneg fun k _ => by split_ifs; exacts [h0 k, (n0 k).le]
  have l0 (m : ℕ) : 0 ≤ level n h m := sum_nonneg fun b _ => w0 b
  have key := share (W := level n h) (fun m => step n0 h0 odds m) (l0 55) (Fintype.card ι)
  have full (b : ι → Bool) : #{k | b k} < 56 + Fintype.card ι := by
    have : #{k | b k} ≤ Fintype.card ι := card_le_univ _
    omega
  have near (b : ι → Bool) : #{k | b k} < 56 ↔ #{k | b k} ≤ 55 := by omega
  rw [sum_level, sum_level] at key
  simp only [full, near, filter_true, sum_weigh] at key
  exact key
end Common.LowBits.Poisson
