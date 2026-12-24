import Pick.Statement

/-! # The ranked pick: the `(i + 1)`-th largest score -/
noncomputable section
namespace Pick
open Classical Finset Real

variable {J : ℕ} (θ : Fin J → ℝ) (i : Fin J)

/-- How many of the values reach `t`. -/
def reach (t : ℝ) : ℕ := (univ.filter fun j => t ≤ θ j).card

lemma reach_anti {s t : ℝ} (h : s ≤ t) : reach θ t ≤ reach θ s :=
  card_le_card fun j hj => by simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact h.trans hj

private lemma set_bdd : BddAbove {t | i.val + 1 ≤ reach θ t} := by
  refine ⟨univ.sup' ⟨i, mem_univ _⟩ θ, fun t ht => ?_⟩
  simp only [Set.mem_ofPred_eq] at ht
  by_contra hlt
  push Not at hlt
  have : reach θ t = 0 := by
    rw [reach, card_eq_zero, filter_eq_empty_iff]
    intro j _ hj
    exact absurd (hj.trans (le_sup' θ (mem_univ j))) (not_le.mpr hlt)
  omega

private lemma set_nonempty : {t | i.val + 1 ≤ reach θ t}.Nonempty := by
  refine ⟨univ.inf' ⟨i, mem_univ _⟩ θ, ?_⟩
  simp only [Set.mem_ofPred_eq, reach]
  have : univ.filter (fun j => univ.inf' ⟨i, mem_univ _⟩ θ ≤ θ j) = univ :=
    filter_true_of_mem fun j _ => inf'_le θ (mem_univ j)
  rw [this, card_univ, Fintype.card_fin]
  exact i.isLt

lemma kthLargest_eq : kthLargest θ i = sSup {t | i.val + 1 ≤ reach θ t} := rfl

/-- If `i + 1` values reach `t`, then `t ≤ θ_(i)`. -/
lemma le_kthLargest {t : ℝ} (h : i.val + 1 ≤ reach θ t) : t ≤ kthLargest θ i :=
  le_csSup (set_bdd θ i) h

/-- At least `i + 1` values reach `θ_(i)`. -/
lemma reach_kthLargest : i.val + 1 ≤ reach θ (kthLargest θ i) := by
  set s := kthLargest θ i with hs
  -- below `s` every point reaches `i + 1` values
  have below : ∀ t < s, i.val + 1 ≤ reach θ t := by
    intro t ht
    obtain ⟨t', ht', htt'⟩ := exists_lt_of_lt_csSup (set_nonempty θ i) ht
    exact ht'.trans (reach_anti θ htt'.le)
  -- a point below `s` with no value in between
  let L := univ.filter fun j => θ j < s
  by_cases hL : L.Nonempty
  · set u := L.sup' hL θ
    have hu : u < s := by
      obtain ⟨j, hj, hju⟩ := exists_mem_eq_sup' hL θ
      show L.sup' hL θ < s; rw [hju]; exact (mem_filter.mp hj).2
    have hsame : reach θ ((u + s) / 2) = reach θ s := by
      unfold reach; congr 1; ext j
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hj
        by_contra hjs
        push Not at hjs
        have : θ j ≤ u := le_sup' θ (mem_filter.mpr ⟨mem_univ _, hjs⟩)
        linarith
      · intro hj; linarith
    rw [← hsame]; exact below _ (by linarith)
  · have hsame : reach θ (s - 1) = reach θ s := by
      unfold reach; congr 1; ext j
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro _
        by_contra hjs
        push Not at hjs
        exact hL ⟨j, mem_filter.mpr ⟨mem_univ _, hjs⟩⟩
      · intro hj; linarith
    rw [← hsame]; exact below _ (by linarith)

/-- Some value reaches `θ_(i)`. -/
lemma exists_le_kthLargest : ∃ j, kthLargest θ i ≤ θ j := by
  have h := reach_kthLargest θ i
  have : (univ.filter fun j => kthLargest θ i ≤ θ j).Nonempty := by
    rw [← card_pos]; unfold reach at h; omega
  obtain ⟨j, hj⟩ := this
  exact ⟨j, (mem_filter.mp hj).2⟩

theorem byAll : ByAll := by
  intro J θ i c
  set s := kthLargest θ i
  set F := univ.filter fun j => s ≤ θ j
  have hF : i.val + 1 ≤ F.card := reach_kthLargest θ i
  have hnn : ∀ j, 0 ≤ max 0 (exp (θ j) - c) := fun j => le_max_left _ _
  have hmono : ∀ j ∈ F, max 0 (exp s - c) ≤ max 0 (exp (θ j) - c) := by
    intro j hj
    have : s ≤ θ j := (mem_filter.mp hj).2
    exact max_le_max le_rfl (by linarith [exp_le_exp.mpr this])
  rw [le_div_iff₀ (by positivity)]
  calc max 0 (exp s - c) * (i.val + 1) ≤ max 0 (exp s - c) * F.card := by
        apply mul_le_mul_of_nonneg_left _ (le_max_left _ _); exact_mod_cast hF
    _ = ∑ j ∈ F, max 0 (exp s - c) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ F, max 0 (exp (θ j) - c) := sum_le_sum hmono
    _ ≤ ∑ j, max 0 (exp (θ j) - c) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hnn j

end Pick
