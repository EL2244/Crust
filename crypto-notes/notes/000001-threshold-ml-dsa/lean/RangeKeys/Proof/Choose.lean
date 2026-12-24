import RangeKeys.Proof.Decode
/-! # The choice of spares -/
noncomputable section
namespace RangeKeys.Progress
open Common Classical Finset Function
open scoped ENNReal
variable {α : Type}

theorem step_perm (x : α) (row : List α) {i : ℕ} (hi : i < row.length + 1) :
    ((x :: row).getD i x :: ((x :: row).set i x).tail).Perm (x :: row) := by
  cases i with
  | zero => simp
  | succ i =>
    have hi : i < row.length := by omega
    simp only [List.getD_cons_succ, List.set_cons_succ, List.tail_cons, List.getD_eq_getElem _ _ hi]
    conv_rhs => rw [← List.set_getElem_self hi]
    rw [List.set_eq_take_append_cons_drop, List.set_eq_take_append_cons_drop, if_pos hi, if_pos hi]
    exact ((List.perm_middle.cons _).trans (List.Perm.swap ..)).trans (List.perm_middle.symm.cons _)
theorem step_length (x : α) (row : List α) (i : ℕ) : ((x :: row).set i x).tail.length = row.length := by simp
theorem sort_perm (row : List α) (us : List ℕ) (h : us.length ≤ row.length) :
    ((sort row us).1 ++ (sort row us).2).Perm row ∧ (sort row us).1.length = us.length := by
  induction us generalizing row with
  | nil => cases row <;> simp [sort]
  | cons u us ih =>
    cases row with
    | nil => simp at h
    | cons x row =>
      have := ih ((x :: row).set (u % (row.length + 1)) x).tail (by rw [step_length]; simpa using h)
      exact ⟨(this.1.cons _).trans (step_perm x row (Nat.mod_lt _ (Nat.succ_pos _))), congrArg (· + 1) this.2⟩
/-- A value modulo `q`, reduced modulo `n`, falls into a set of `k` residues with chance at most `k (1/n + 1/q)`. -/
theorem residue_le {n : ℕ} (hn : 0 < n) (S : Finset ℕ) :
    mean (unif Fq) (fun u => ind (u.val % n ∈ S)) ≤ #S * (1 / n + 1 / q) := by
  have one (i : ℕ) : mean (unif Fq) (fun u => ind (u.val % n = i)) ≤ 1 / n + 1 / q := by
    have h := mean_unif_set {u : Fq | u.val % n = i} (q / n + 1) (by
      have : Set.InjOn (fun u : Fq => u.val / n) {u | u.val % n = i} := fun u hu u' hu' e => ZMod.val_injective _ (by
        rw [← Nat.div_add_mod u.val n, ← Nat.div_add_mod u'.val n, show u.val / n = u'.val / n from e,
          show u.val % n = i from hu, show u'.val % n = i from hu'])
      rw [← this.encard_image, ← card_range (q / n + 1), ← Set.encard_coe_eq_coe_finsetCard]
      refine Set.encard_le_encard ?_
      rintro _ ⟨u, -, rfl⟩
      exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt u).le))))
    simp only [Set.mem_ofPred_eq, card_fq] at h
    refine h.trans ?_
    rw [Nat.cast_add, Nat.cast_one, ENNReal.add_div]
    refine add_le_add ?_ le_rfl
    have q0 : (q : ℝ≥0∞) ≠ 0 := by norm_num [q]
    rw [ENNReal.div_le_iff q0 (ENNReal.natCast_ne_top _), one_div, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hn.ne')) (.inl (ENNReal.natCast_ne_top _))]
    exact_mod_cast Nat.div_mul_le_self q n
  refine le_trans (mean_ind_mono _ fun u _ hu => ?_) ((mean_ind_exists_le S _ fun i (u : Fq) => u.val % n = i).trans
    ((sum_le_sum fun i _ => one i).trans (by rw [sum_const, nsmul_eq_mul])))
  exact ⟨_, hu, rfl⟩
/-- The chance that no spare is false, as a product. -/
theorem misses_le (bad : α → Bool) (ξ : ℕ) (row : List α) (h : ξ ≤ row.length) :
    mean (each ξ fun _ => unif Fq) (fun u => ind (∀ x ∈ (sort row (List.ofFn fun i => (u i).val)).1, ¬ bad x)) ≤
      ∏ i ∈ range ξ, ((row.length - row.countP bad - i : ℕ) * (1 / (row.length - i : ℕ) + 1 / q) : ℝ≥0∞) := by
  induction ξ generalizing row with
  | zero => exact (mean_ind_le_one _ _).trans (by simp)
  | succ ξ ih =>
    cases row with
    | nil => simp at h
    | cons x row =>
      let S := (range (row.length + 1)).filter fun i => ¬ bad ((x :: row).getD i x)
      have hS : #S = (x :: row).length - (x :: row).countP bad := by
        have e : (List.range (row.length + 1)).map (fun i => (x :: row).getD i x) = x :: row :=
          List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getElem?_eq_getElem h2]
        have c : #S = (x :: row).countP fun y => ¬ bad y := by
          conv_rhs => rw [← e, List.countP_map, List.countP_eq_length_filter]
          rfl
        have := List.length_eq_countP_add_countP bad (l := x :: row)
        omega
      rw [prod_range_succ', each_succ, mean_bind']
      simp only [mean_bind', mean_pure', List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, sort, List.forall_mem_cons, ind_and,
        mean_mul]
      refine (mean_mono _ (g' := fun u : Fq => ind (u.val % (row.length + 1) ∈ S) * ∏ i ∈ range ξ,
        (((x :: row).length - (x :: row).countP bad - (i + 1) : ℕ) * (1 / ((x :: row).length - (i + 1) : ℕ) + 1 / q) : ℝ≥0∞))
        fun u _ => ?_).trans ?_
      · have lt := Nat.mod_lt u.val (Nat.succ_pos row.length)
        by_cases b : bad ((x :: row).getD (u.val % (row.length + 1)) x)
        · rw [ind_neg (not_not.2 b), zero_mul]; exact zero_le
        · rw [ind_pos b, ind_pos (mem_filter.2 ⟨mem_range.2 lt, b⟩), one_mul, one_mul]
          refine (ih _ (by rw [step_length]; simpa using h)).trans (le_of_eq (prod_congr rfl fun i _ => ?_))
          have := (step_perm x row lt).countP_eq bad
          rw [List.countP_cons_of_neg b] at this
          rw [this, step_length, List.length_cons, Nat.add_sub_add_right]
          congr 2
          omega
      · rw [mean_mul_const, mul_comm]
        refine mul_le_mul' le_rfl ((residue_le (Nat.succ_pos _) S).trans (le_of_eq ?_))
        rw [hS]; rfl
theorem prod_le_choose (g n ξ : ℕ) (h : ξ ≤ n) :
    ∏ i ∈ range ξ, ((g - i : ℕ) * (1 / (n - i : ℕ) + 1 / q) : ℝ≥0∞) ≤ (g.choose ξ : ℝ≥0∞) / n.choose ξ * (1 + n / q) ^ ξ := by
  have one (i) (hi : i ∈ range ξ) : ((g - i : ℕ) * (1 / (n - i : ℕ) + 1 / q) : ℝ≥0∞) ≤
      ((g - i : ℕ) : ℝ≥0∞) * ((n - i : ℕ) : ℝ≥0∞)⁻¹ * (1 + n / q) := by
    have p : ((n - i : ℕ) : ℝ≥0∞) ≠ 0 := by have := mem_range.1 hi; exact_mod_cast (by omega : n - i ≠ 0)
    rw [mul_assoc, mul_add ((n - i : ℕ) : ℝ≥0∞)⁻¹, mul_one, one_div]
    refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
    rw [← mul_div_assoc]
    refine ENNReal.div_le_div_right ?_ _
    rw [← ENNReal.inv_mul_cancel p (ENNReal.natCast_ne_top _)]
    exact mul_le_mul' le_rfl (by exact_mod_cast Nat.sub_le n i)
  refine (prod_le_prod' one).trans (le_of_eq ?_)
  have f0 : ((ξ.factorial : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast ξ.factorial_ne_zero
  rw [prod_mul_distrib, prod_const, card_range, prod_mul_distrib, ← ENNReal.prod_inv_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul, ← div_eq_mul_inv,
    ENNReal.mul_div_mul_left _ _ f0 (ENNReal.natCast_ne_top _)]
  exact fun _ _ _ _ _ => .inr (ENNReal.natCast_ne_top _)
theorem chooses : Chooses := by
  refine ⟨fun _ => sort_perm, fun α row bad ξ h => ?_, fun n i hn => ?_⟩
  · intro n j
    rw [← mean_ind, unif_pi]
    exact (misses_le bad ξ row h).trans (prod_le_choose _ _ ξ h)
  · rw [← mean_ind]; simpa using residue_le hn {i}
end RangeKeys.Progress
