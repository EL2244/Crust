import Glaze.Menu.Statement.Readers

/-! # How many signers must read a proof: proofs -/

noncomputable section

namespace Glaze.Menu

open Finset

variable {N : ℕ}

theorem holdsAll_eq (μ : PMF (Finset (Fin N))) (C : Finset (Fin N)) :
    holdsAll μ C = ∑ R, if R ⊆ C then (μ R).toReal else 0 := by
  unfold holdsAll
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
  · refine sum_congr rfl fun R _ => ?_
    by_cases h : R ⊆ C <;> simp [Set.indicator, h]
  · intro R _
    by_cases h : R ⊆ C <;> simp [Set.indicator, h, μ.apply_ne_top]

theorem holdsAll_nonneg (μ : PMF (Finset (Fin N))) (C : Finset (Fin N)) : 0 ≤ holdsAll μ C := ENNReal.toReal_nonneg

theorem sum_mass (μ : PMF (Finset (Fin N))) : ∑ R, (μ R).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun R _ => μ.apply_ne_top R, ← tsum_fintype (L := .unconditional _), μ.tsum_coe]
  rfl

/-- A set of fellows with the signer makes a coalition. -/
theorem coalition_insert {S D : Finset (Fin N)} {T : ℕ} {j : Fin N} (hT : 2 ≤ T) (hj : j ∈ S)
    (hD : D ∈ (S.erase j).powersetCard (T - 2)) : Coalition S T j (insert j D) := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hD
  have hn : j ∉ D := fun h => (notMem_erase j S) (h1 h)
  refine ⟨insert_subset hj (h1.trans (erase_subset _ _)), ?_, mem_insert_self _ _⟩
  rw [card_insert_of_notMem hn, h2]; omega

/-- A set of at most `v` readers lies among at least as many sets of fellows as a set of `v`. -/
theorem count_le {A R : Finset (Fin N)} {k v : ℕ} (hR : R ⊆ A) (hv : R.card ≤ v) (hvk : v ≤ k) (hk : k ≤ A.card) :
    (A.card - v).choose (k - v) ≤ ((A.powersetCard k).filter (R ⊆ ·)).card := by
  obtain ⟨R', h1, h2, h3⟩ := exists_subsuperset_card_eq hR hv (hvk.trans hk)
  rw [← h3, ← card_filter_powersetCard_subset R' A k h2 (h3 ▸ hvk)]
  exact card_le_card fun D hD => mem_filter.2 ⟨(mem_filter.1 hD).1, h1.trans (mem_filter.1 hD).2⟩

theorem ratio_eq {a k v : ℕ} (hvk : v ≤ k) (hk : k ≤ a) :
    (k.choose v : ℝ) / a.choose v = ((a - v).choose (k - v) : ℝ) / a.choose k := by
  have h1 : (a.choose v : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (hvk.trans hk)).ne'
  have h2 : (a.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
  rw [div_eq_div_iff h1 h2]
  have := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul (n := a) hvk)
  push_cast at this
  linarith

theorem readersClaim : ReadersClaim := by
  intro N T v S j μ hT hTS hj hμ
  set A := S.erase j with hA
  have hAc : A.card = S.card - 1 := card_erase_of_mem hj
  have hk : T - 2 ≤ A.card := by omega
  have hne : (A.powersetCard (T - 2)).Nonempty := powersetCard_nonempty.2 hk
  by_cases hv : v ≤ T - 2
  swap
  · obtain ⟨D, hD⟩ := hne
    refine ⟨insert j D, coalition_insert hT hj hD, ?_⟩
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]
    exact holdsAll_nonneg _ _
  rw [← hAc, ratio_eq hv hk]
  have hF : (0 : ℝ) < A.card.choose (T - 2) := Nat.cast_pos.2 (Nat.choose_pos hk)
  have key : ∑ _D ∈ A.powersetCard (T - 2), ((A.card - v).choose (T - 2 - v) : ℝ) / A.card.choose (T - 2) ≤
      ∑ D ∈ A.powersetCard (T - 2), holdsAll μ (insert j D) := by
    rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_div_cancel₀ _ hF.ne']
    simp only [holdsAll_eq]
    rw [sum_comm]
    calc ((A.card - v).choose (T - 2 - v) : ℝ) = ∑ R, (μ R).toReal * ((A.card - v).choose (T - 2 - v) : ℝ) := by
          rw [← sum_mul, sum_mass, one_mul]
      _ ≤ _ := by
          refine sum_le_sum fun R _ => ?_
          by_cases hR : R ∈ μ.support
          · obtain ⟨h1, h2⟩ := hμ R hR
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
            refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((count_le h1 h2 hv hk).trans (card_le_card ?_)))
              ENNReal.toReal_nonneg
            exact fun D hD => mem_filter.2 ⟨(mem_filter.1 hD).1, (mem_filter.1 hD).2.trans (subset_insert _ _)⟩
          · have : μ R = 0 := by simpa using hR
            simp [this]
  obtain ⟨D, hD, h⟩ := exists_le_of_sum_le hne key
  exact ⟨insert j D, coalition_insert hT hj hD, h⟩

theorem meanClaim : MeanClaim := by
  intro N T S j μ hT hTS hj hμ
  set A := S.erase j with hA
  have hAc : A.card = S.card - 1 := card_erase_of_mem hj
  have hk : T - 2 ≤ A.card := by omega
  have hne : (A.powersetCard (T - 2)).Nonempty := powersetCard_nonempty.2 hk
  have hF : (0 : ℝ) < A.card.choose (T - 2) := Nat.cast_pos.2 (Nat.choose_pos hk)
  rw [← hAc]
  have key : ∑ _D ∈ A.powersetCard (T - 2), ∑ R, (μ R).toReal * (((T - 2).choose R.card : ℝ) / A.card.choose R.card) ≤
      ∑ D ∈ A.powersetCard (T - 2), holdsAll μ (insert j D) := by
    rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_sum]
    simp only [holdsAll_eq]
    rw [sum_comm]
    refine sum_le_sum fun R _ => ?_
    by_cases hR : R ∈ μ.support
    · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_left_comm, mul_comm (_ : ℝ) (μ R).toReal]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hv : R.card ≤ T - 2
      · rw [ratio_eq hv hk, mul_div_cancel₀ _ hF.ne']
        refine Nat.cast_le.2 ((count_le (hμ R hR) le_rfl hv hk).trans (card_le_card ?_))
        exact fun D hD => mem_filter.2 ⟨(mem_filter.1 hD).1, (mem_filter.1 hD).2.trans (subset_insert _ _)⟩
      · rw [Nat.choose_eq_zero_of_lt (by omega : T - 2 < R.card), Nat.cast_zero, zero_div, mul_zero]
        exact Nat.cast_nonneg _
    · have : μ R = 0 := by simpa using hR
      simp [this]
  obtain ⟨D, hD, h⟩ := exists_le_of_sum_le hne key
  exact ⟨insert j D, coalition_insert hT hj hD, h⟩

theorem safe_iff {S R : Finset (Fin N)} {T : ℕ} {j : Fin N} (hT : 2 ≤ T) (hTS : T ≤ S.card) (hj : j ∈ S)
    (hR : R ⊆ S.erase j) : Safe S T j R ↔ T - 1 ≤ R.card := by
  have hn : j ∉ R := fun h => (notMem_erase j S) (hR h)
  constructor
  · intro hs
    by_contra hlt
    have hAc : (S.erase j).card = S.card - 1 := card_erase_of_mem hj
    obtain ⟨D, h1, h2, h3⟩ := exists_subsuperset_card_eq (n := T - 2) hR (by omega) (by omega)
    exact hs _ (coalition_insert hT hj (mem_powersetCard.2 ⟨h2, h3⟩)) (h1.trans (subset_insert _ _))
  · rintro hle C ⟨_, hC, hjC⟩ hRC
    have := card_le_card (insert_subset hjC hRC)
    rw [card_insert_of_notMem hn] at this
    omega

/-- Pairs of a proof and a reader, counted in two ways. -/
theorem count_pairs {S : Finset (Fin N)} {R : Fin N → Finset (Fin N)} (hR : ∀ j ∈ S, R j ⊆ S.erase j) :
    ∑ i ∈ S, (S.filter fun j => i ∈ R j).card = ∑ j ∈ S, (R j).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 ((hR j hj).trans (erase_subset _ _))]

theorem fixedClaim : FixedClaim := by
  intro N T S R hT hTS hR
  refine ⟨fun j hj => safe_iff hT hTS hj (hR j hj), fun hs => ?_⟩
  rw [count_pairs hR, mul_comm, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun j hj => (safe_iff hT hTS hj (hR j hj)).1 (hs j hj)

theorem two_rpow_le {a : ℕ} {x : ℝ} (hx : 0 < x) (h : x ^ 10 ≤ 2 ^ a) : (2 : ℝ) ^ (-((a : ℝ) / 10)) ≤ 1 / x := by
  rw [Real.rpow_neg (by norm_num), one_div]
  refine inv_anti₀ hx ?_
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_natCast ((2 : ℝ) ^ ((a : ℝ) / 10)), ← Real.rpow_mul (by norm_num)]
  rw [show (a : ℝ) / 10 * ((10 : ℕ) : ℝ) = a by push_cast; ring, Real.rpow_natCast, Real.rpow_natCast]
  exact h

theorem readerFigures : ReaderFigures := by
  have c1 : (18 - 1).choose 15 = 136 := by decide +kernel
  have c2 : (25 - 1).choose 15 = 1307504 := by decide +kernel
  have c0 : (17 - 2).choose 15 = 1 := by decide +kernel
  unfold ReaderFigures
  rw [c0, c1, c2]
  constructor
  · have := two_rpow_le (a := 71) (x := 136) (by norm_num) (by norm_num)
    convert this using 2 <;> norm_num
  · have := two_rpow_le (a := 204) (x := 1307504) (by norm_num) (by norm_num)
    convert this using 2 <;> norm_num

end Glaze.Menu

end
