import Common.LowBits.Proof.Plan
/-! # Patterns of hints

Clearing one hint of a pattern with 55 hints gives a pattern with 54. Counting these pairs in two ways bounds the weight
of the first kind by `O / 55` times the weight of the second, where `O` is the sum of the odds of a hint. -/
noncomputable section
namespace Common.LowBits
open Classical Finset Function
open scoped BigOperators

theorem sum_le_of_injOn {α β : Type} {s : Finset α} {t : Finset β} (f : α → β) (g : β → ℝ) (hf : Set.InjOn f s)
    (hm : ∀ x ∈ s, f x ∈ t) (hg : ∀ y ∈ t, 0 ≤ g y) : ∑ x ∈ s, g (f x) ≤ ∑ y ∈ t, g y := by
  rw [← sum_image hf]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hm) fun y hy _ => hg y hy

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem card_clear {b : ι → Bool} {k : ι} (hk : b k = true) : #{i | update b k false i} + 1 = #{i | b i} := by
  have : ({i | update b k false i} : Finset ι) = ({i | b i} : Finset ι).erase k := by
    ext i
    by_cases h : i = k <;> simp [h]
  rw [this, card_erase_add_one (by simpa using hk)]

omit [Fintype ι] in
theorem clear_injOn (k : ι) {s : Finset (ι → Bool)} (hs : ∀ b ∈ s, b k = true) :
    Set.InjOn (fun b : ι → Bool => update b k false) s := fun b hb b' hb' h => funext fun i => by
  by_cases hi : i = k
  · rw [hi, hs b hb, hs b' hb']
  · simpa [hi] using congrFun h i

omit [Fintype ι] in
theorem prod_clear (n h : ι → ℝ) (U : Finset ι) (b : ι → Bool) (k : ι) :
    ∏ i ∈ U.erase k, (if update b k false i then h i else n i) = ∏ i ∈ U.erase k, (if b i then h i else n i) :=
  prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]

theorem ratio : Ratio := by
  intro ι _ _ n h j hι hh
  have h0 (k : ι) : 0 ≤ h k := (hh k).1
  have n0 (k : ι) : 0 ≤ n k := by linarith [(hh k).1, (hh k).2]
  set W : (ι → Bool) → ℝ := fun b => ∏ k ∈ univ.erase j, (if b k then h k else n k) with hW
  have P0 (U : Finset ι) (b : ι → Bool) : 0 ≤ ∏ k ∈ U, (if b k then h k else n k) :=
    prod_nonneg fun k _ => by split_ifs; exacts [h0 k, n0 k]
  set T : ℝ := ∑ b : ι → Bool with b j = false ∧ #{k | b k} ≤ 54, W b with hT
  have T0 : 0 ≤ T := sum_nonneg fun b _ => P0 _ b
  set S : Finset (ι → Bool) := {b | b j = false ∧ #{k | b k} = 55} with hS
  have one (k : ι) : ∑ b ∈ S with b k = true, W b ≤ 200508 / 322875 * T := by
    have step : ∀ b ∈ S.filter (· k = true), W b ≤ 200508 / 322875 * W (update b k false) := by
      intro b hb
      obtain ⟨hb, hk⟩ := mem_filter.1 hb
      have hj := (mem_filter.1 hb).2.1
      have hkj : k ∈ univ.erase j := mem_erase.2 ⟨fun e => by simp [← e, hk] at hj, mem_univ _⟩
      simp only [hW]
      rw [← mul_prod_erase _ _ hkj, ← mul_prod_erase _ _ hkj, prod_clear, if_pos hk, update_self,
        if_neg Bool.false_ne_true, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [(hh k).2]) (P0 _ b)
    refine (sum_le_sum step).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_of_injOn _ W (clear_injOn k fun b hb => (mem_filter.1 hb).2)
      (fun b hb => ?_) fun b _ => P0 _ b) (by norm_num)
    obtain ⟨hb, hk⟩ := mem_filter.1 hb
    obtain ⟨hj, hc⟩ := (mem_filter.1 hb).2
    have := card_clear hk
    refine mem_filter.2 ⟨mem_univ _, ?_, by omega⟩
    by_cases e : j = k
    · rw [e, update_self]
    · rw [update_of_ne e, hj]
  have top : ∑ b ∈ S, W b ≤ 18 * T := by
    have e1 : ∑ b ∈ S, 55 * W b = ∑ k, ∑ b ∈ S with b k = true, W b := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun b hb => ?_
      rw [← sum_filter, sum_const, (mem_filter.1 hb).2.2, nsmul_eq_mul, Nat.cast_ofNat]
    have e2 : ∑ k, ∑ b ∈ S with b k = true, W b ≤ Fintype.card ι * (200508 / 322875 * T) := by
      refine (sum_le_sum fun k _ => one k).trans ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
    have e3 : (Fintype.card ι : ℝ) ≤ 1536 := by exact_mod_cast hι
    rw [← e1, ← mul_sum] at e2
    nlinarith
  have low : ∑ b ∈ (univ.filter fun b : ι → Bool => #{k | b k} ≤ 55) with ¬ b j = true,
      ∏ k, (if b k then h k else n k) ≤ n j * (19 * T) := by
    have : ∑ b ∈ (univ.filter fun b : ι → Bool => #{k | b k} ≤ 55) with ¬ b j = true,
        ∏ k, (if b k then h k else n k) = n j * (T + ∑ b ∈ S, W b) := by
      rw [hT, hS, ← sum_union (disjoint_filter.2 fun b _ h1 h2 => by omega), mul_sum]
      refine sum_congr (Finset.ext fun b => ?_) fun b hb => ?_
      · simp only [mem_filter, mem_univ, true_and, mem_union, Bool.not_eq_true]
        cases b j
        · simp only [and_true, true_and]
          omega
        · simp
      · have hj : b j = false := by
          simp only [mem_filter, mem_univ, true_and, mem_union] at hb
          tauto
        rw [← mul_prod_erase _ _ (mem_univ j), hj, if_neg Bool.false_ne_true]
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) (n0 j)
  have high : ∑ b ∈ (univ.filter fun b : ι → Bool => #{k | b k} ≤ 55) with b j = true,
      ∏ k, (if b k then h k else n k) ≤ h j * T := by
    have : ∀ b ∈ (univ.filter fun b : ι → Bool => #{k | b k} ≤ 55).filter (· j = true),
        ∏ k, (if b k then h k else n k) = h j * W (update b j false) := by
      intro b hb
      simp only [hW]
      rw [← mul_prod_erase _ _ (mem_univ j), prod_clear, if_pos (mem_filter.1 hb).2]
    rw [sum_congr rfl this, ← mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_of_injOn _ W (clear_injOn j fun b hb => (mem_filter.1 hb).2)
      (fun b hb => ?_) fun b _ => P0 _ b) (h0 j)
    obtain ⟨hb, hk⟩ := mem_filter.1 hb
    have := card_clear hk
    have := (mem_filter.1 hb).2
    exact mem_filter.2 ⟨mem_univ _, update_self .., by omega⟩
  rw [← sum_filter_add_sum_filter_not _ (fun b : ι → Bool => b j = true)]
  nlinarith [mul_nonneg (h0 j) T0]
end Common.LowBits
