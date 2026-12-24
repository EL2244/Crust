import Glaze.Menu.Proof.Readers

/-! # Readers of a proof at 17 of 25, and controls -/

noncomputable section

namespace Glaze.Menu.Witness

open Finset

variable {N : ℕ}

theorem holdsAll_pure (R C : Finset (Fin N)) : holdsAll (PMF.pure R) C = if R ⊆ C then 1 else 0 := by
  unfold holdsAll
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases h : R ⊆ C <;> simp [h]

/-- Witness: a uniform set of `v` other signers lies in each coalition with just the chance of the bound. -/
theorem tight (N T v : ℕ) (S : Finset (Fin N)) (j : Fin N) (hj : j ∈ S) (hv : v ≤ S.card - 1) :
    ∃ μ : PMF (Finset (Fin N)), (∀ R ∈ μ.support, R ⊆ S.erase j ∧ R.card ≤ v) ∧
      ∀ C, Coalition S T j C → holdsAll μ C = ((T - 2).choose v : ℝ) / (S.card - 1).choose v := by
  have hA : (S.erase j).card = S.card - 1 := card_erase_of_mem hj
  have hne : ((S.erase j).powersetCard v).Nonempty := powersetCard_nonempty.2 (hA ▸ hv)
  refine ⟨PMF.uniformOfFinset _ hne, fun R hR => ?_, fun C ⟨h1, h2, h3⟩ => ?_⟩
  · rw [PMF.support_uniformOfFinset, mem_coe, mem_powersetCard] at hR
    exact ⟨hR.1, hR.2.le⟩
  · have e : ((S.erase j).powersetCard v).filter (· ⊆ C) = (C.erase j).powersetCard v := by
      ext R
      simp only [mem_filter, mem_powersetCard, subset_erase]
      constructor
      · rintro ⟨⟨⟨_, b⟩, c⟩, d⟩; exact ⟨⟨d, b⟩, c⟩
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨⟨a.trans h1, b⟩, c⟩, a⟩
    have hC : (C.erase j).card = T - 2 := by rw [card_erase_of_mem h3, h2]; omega
    unfold holdsAll
    rw [PMF.toOuterMeasure_uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      card_powersetCard, hA, ← hC, ← card_powersetCard v (C.erase j), ← e]
    congr 3
    ext R
    simp

/-- Witness: at `T = 17` with 25 signers, 15 uniform readers lie in each coalition with chance 1/1,307,504, and a coalition
exists. -/
theorem tight_25 (j : Fin 25) : ∃ μ : PMF (Finset (Fin 25)), (∀ R ∈ μ.support, R ⊆ univ.erase j ∧ R.card ≤ 15) ∧
    (∃ C, Coalition univ 17 j C) ∧ ∀ C, Coalition univ 17 j C → holdsAll μ C = 1 / 1307504 := by
  obtain ⟨μ, h1, h2⟩ := tight 25 17 15 univ j (mem_univ j) (by simp)
  obtain ⟨C, hC, _⟩ := readersClaim 25 17 15 univ j μ (by norm_num) (by simp) (mem_univ j) h1
  refine ⟨μ, h1, ⟨C, hC⟩, fun C hC => ?_⟩
  have c2 : (25 - 1).choose 15 = 1307504 := by decide +kernel
  rw [h2 C hC, card_univ, Fintype.card_fin, c2]
  norm_num

/-- The 16 parties after `j` in cyclic order. -/
def after (j : Fin 25) : Finset (Fin 25) := univ.filter fun i => 1 ≤ (i - j).val ∧ (i - j).val ≤ 16

theorem after_sub : ∀ j, after j ⊆ univ.erase j := by decide +kernel
theorem card_after : ∀ j, (after j).card = 16 := by decide +kernel

/-- Witness: at 17 of 25 the 16 parties after a signer are safe readers, and each signer reads just 16 proofs. -/
theorem ring : (∀ j, after j ⊆ univ.erase j ∧ Safe univ 17 j (after j)) ∧
    ∀ i, (univ.filter fun j => i ∈ after j).card = 16 :=
  ⟨fun j => ⟨after_sub j, (safe_iff (by norm_num) (by simp) (mem_univ j) (after_sub j)).2 (card_after j).ge⟩,
    by decide +kernel⟩

/-- Control: if 16 signers may read where the bound counts 15, no coalition of 16 reaches the bound. -/
theorem one_more (j : Fin 25) : ∃ μ : PMF (Finset (Fin 25)), (∀ R ∈ μ.support, R ⊆ univ.erase j ∧ R.card ≤ 16) ∧
    ∀ C, Coalition univ 17 j C → holdsAll μ C < ((17 - 2).choose 15 : ℝ) / (25 - 1).choose 15 := by
  refine ⟨PMF.pure (after j), fun R hR => ?_, fun C hC => ?_⟩
  · obtain rfl : R = after j := by simpa using hR
    exact ⟨after_sub j, (card_after j).le⟩
  · rw [holdsAll_pure, if_neg ((ring.1 j).2 C hC)]
    exact div_pos (Nat.cast_pos.2 (Nat.choose_pos (by norm_num))) (Nat.cast_pos.2 (Nat.choose_pos (by norm_num)))

/-- Control: if the readers may follow the coalition, one reader outside it is never held, against a bound of 15/24. -/
theorem follows (j : Fin 25) (C : Finset (Fin 25)) (hC : Coalition univ 17 j C) :
    ∃ μ : PMF (Finset (Fin 25)), (∀ R ∈ μ.support, R ⊆ univ.erase j ∧ R.card ≤ 1) ∧ holdsAll μ C = 0 ∧
      ((17 - 2).choose 1 : ℝ) / (25 - 1).choose 1 = 15 / 24 := by
  obtain ⟨-, h2, h3⟩ := hC
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by rw [h2]; simp)
  refine ⟨PMF.pure {i}, fun R hR => ?_, ?_, by norm_num⟩
  · obtain rfl : R = {i} := by simpa using hR
    exact ⟨by simpa using fun e : i = j => hi (e ▸ h3), by simp⟩
  · rw [holdsAll_pure, if_neg (by simpa using hi)]

/-- Control: with fewer than `T - 1` signers, or at `T = 1`, no coalition holds the signer. -/
theorem no_coalition (N T : ℕ) (S C : Finset (Fin N)) (j : Fin N) (h : S.card < T - 1 ∨ T = 1) : ¬ Coalition S T j C := by
  rintro ⟨h1, h2, h3⟩
  have := card_le_card h1
  have := card_pos.2 ⟨j, h3⟩
  omega

/-- Control: 16 readers are not safe at 17 of 25 if the signer counts among them. -/
theorem own_reader : ∃ R : Finset (Fin 25), R.card = 16 ∧ ¬ Safe univ 17 0 R := by
  refine ⟨univ.filter fun i => i.val < 16, by decide +kernel, fun h => h _ ⟨subset_univ _, ?_, ?_⟩ Subset.rfl⟩ <;>
    decide +kernel

/-- Witness: at 17 of 25, let no signer or the 16 after `j` read, each with chance 1/2. The bound under the cap 16 is 0, while
the mean with no cap is 1/2, which each coalition meets. -/
theorem mean_met (j : Fin 25) : ∃ μ : PMF (Finset (Fin 25)), (∀ R ∈ μ.support, R ⊆ univ.erase j ∧ R.card ≤ 16) ∧
    ((17 - 2).choose 16 : ℝ) / (25 - 1).choose 16 = 0 ∧
    ∑ R, (μ R).toReal * (((17 - 2).choose R.card : ℝ) / (25 - 1).choose R.card) = 1 / 2 ∧
    ∀ C, Coalition univ 17 j C → holdsAll μ C = 1 / 2 := by
  have hne : (∅ : Finset (Fin 25)) ≠ after j := fun e => by simpa [← e] using card_after j
  have h0 : (17 - 2).choose 16 = 0 := Nat.choose_eq_zero_of_lt (by norm_num)
  let μ := PMF.uniformOfFinset ({∅, after j} : Finset (Finset (Fin 25))) (insert_nonempty _ _)
  have hm (R : Finset (Fin 25)) : (μ R).toReal = if R ∈ ({∅, after j} : Finset (Finset (Fin 25))) then 1 / 2 else 0 := by
    rw [PMF.uniformOfFinset_apply, card_pair hne]
    split_ifs <;> simp
  have hs (f : Finset (Fin 25) → ℝ) : ∑ R, (μ R).toReal * f R = (f ∅ + f (after j)) / 2 := by
    simp only [hm, ite_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_pair hne]
    ring
  refine ⟨μ, fun R hR => ?_, by simp, ?_, fun C hC => ?_⟩
  · rw [PMF.support_uniformOfFinset, mem_coe, mem_insert, mem_singleton] at hR
    rcases hR with rfl | rfl
    · simp
    · exact ⟨after_sub j, (card_after j).le⟩
  · rw [hs, card_after, h0]; simp
  · have := hs fun R => if R ⊆ C then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, empty_subset, if_true, if_neg ((ring.1 j).2 C hC), add_zero] at this
    rw [holdsAll_eq, this]

end Glaze.Menu.Witness

end
