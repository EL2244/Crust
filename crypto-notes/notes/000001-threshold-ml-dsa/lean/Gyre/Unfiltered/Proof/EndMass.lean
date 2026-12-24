import Common.MLDSA
open Common

noncomputable section
namespace Gyre.Unfiltered.Ending
open Classical Finset
open scoped ENNReal

theorem mass_agree {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (S : Finset ι) (o₀ : ι → β) :
    ∑' o : ι → β, PMF.uniformOfFintype (ι → β) o * (if ∀ i ∈ S, o i = o₀ i then 1 else 0) =
      (Fintype.card β : ℝ≥0∞)⁻¹ ^ S.card := by
  have hc : (Fintype.card β : ℝ≥0∞) ≠ 0 := by simp
  have hcount : (univ.filter fun o : ι → β => ∀ i ∈ S, o i = o₀ i).card = Fintype.card β ^ (Fintype.card ι - S.card) := by
    have : (univ.filter fun o : ι → β => ∀ i ∈ S, o i = o₀ i) =
        Fintype.piFinset fun i => if i ∈ S then {o₀ i} else univ := by
      ext o
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      refine forall_congr' fun i => ?_
      split_ifs with h <;> simp [h]
    rw [this, Fintype.card_piFinset]
    simp only [apply_ite Finset.card, card_singleton, card_univ]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    rw [← Finset.card_univ, ← Finset.card_sdiff_of_subset (subset_univ S)]
    congr 1; ext i; simp
  rw [tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_const, hcount, nsmul_eq_mul, Fintype.card_fun]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.card_le_univ S)
  rw [hk, Nat.add_sub_cancel_left]
  push_cast
  rw [pow_add, ENNReal.mul_inv (by simp [hc]) (by simp), ENNReal.inv_pow, mul_left_comm,
    ENNReal.mul_inv_cancel (by simp [hc]) (by simp), mul_one]

theorem length_take {m : ℕ} (hm : m ≤ 256) (o : Out) : (take m o).length = m := by
  rw [take, List.length_take, List.length_ofFn, min_eq_left hm]

theorem take_eq_iff (o o' : Out) :
    take 64 o = take 64 o' → ∀ i ∈ univ.filter (fun i : Fin 256 => i.val < 64), o i = o' i := by
  intro h i hi
  have hi : i.val < 64 := (mem_filter.1 hi).2
  have := congrArg (·[i.val]?) h
  simp only [take, List.getElem?_take, if_pos hi, List.getElem?_ofFn, i.isLt, dif_pos, Option.some.injEq] at this
  exact this

theorem mass_prefix (o' : Out) :
    ∑' o : Out, PMF.uniformOfFintype Out o * (if take 64 o = take 64 o' then 1 else 0) ≤ 2⁻¹ ^ 512 := by
  have h := mass_agree (univ.filter fun i : Fin 256 => i.val < 64) o'
  have hc : (univ.filter fun i : Fin 256 => i.val < 64).card = 64 := by decide +kernel
  have e : ((Fintype.card (Fin 256) : ℝ≥0∞))⁻¹ ^ 64 = 2⁻¹ ^ 512 := by
    rw [Fintype.card_fin, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ENNReal.inv_pow, ← pow_mul]
  rw [hc, e] at h
  rw [← h]
  refine ENNReal.tsum_le_tsum fun o => mul_le_mul_right ?_ _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (take_eq_iff o o' h1) h2
  · exact zero_le
  · exact le_rfl

abbrev Log := List (Bytes × Out)
def Fresh (L : Log) (o : Out) : Prop := ∀ b ∈ L, take 64 o ≠ take 64 b.2

theorem mass_stale (L : Log) :
    ∑' o : Out, PMF.uniformOfFintype Out o * (if Fresh L o then 0 else 1) ≤ L.length * 2⁻¹ ^ 512 := by
  induction L with
  | nil => simp [Fresh]
  | cons b L ih =>
    calc _ ≤ ∑' o : Out, (PMF.uniformOfFintype Out o * (if Fresh L o then 0 else 1) +
          PMF.uniformOfFintype Out o * (if take 64 o = take 64 b.2 then 1 else 0)) := by
          refine ENNReal.tsum_le_tsum fun o => ?_
          rw [← mul_add]
          refine mul_le_mul_right ?_ _
          by_cases h1 : Fresh L o
          · by_cases h2 : take 64 o = take 64 b.2
            · rw [if_pos h1, if_pos h2, zero_add]; split_ifs <;> simp
            · rw [if_pos]; · exact zero_le
              intro c hc
              rcases List.mem_cons.1 hc with rfl | hc
              exacts [h2, h1 c hc]
          · rw [if_neg h1]; exact le_add_right (by split_ifs <;> simp)
      _ ≤ L.length * 2⁻¹ ^ 512 + 2⁻¹ ^ 512 := by
          rw [ENNReal.tsum_add]; exact add_le_add ih (mass_prefix b.2)
      _ = _ := by rw [List.length_cons]; push_cast; rw [add_mul, one_mul]

theorem mean_fresh (L : Log) {f g : Out → ℝ≥0∞} {ε : ℝ≥0∞} (hf : ∀ o, f o ≤ 1) (h : ∀ o, Fresh L o → f o ≤ g o + ε) :
    ∑' o, PMF.uniformOfFintype Out o * f o ≤ ∑' o, PMF.uniformOfFintype Out o * g o + (ε + L.length * 2⁻¹ ^ 512) := by
  calc _ ≤ ∑' o, (PMF.uniformOfFintype Out o * g o + (PMF.uniformOfFintype Out o * ε +
          PMF.uniformOfFintype Out o * (if Fresh L o then 0 else 1))) := by
        refine ENNReal.tsum_le_tsum fun o => ?_
        rw [← mul_add, ← mul_add]
        refine mul_le_mul_right ?_ _
        split_ifs with h1
        · rw [add_zero]; exact h o h1
        · exact (hf o).trans (le_add_left le_add_self)
    _ ≤ _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        exact add_le_add le_rfl (add_le_add le_rfl (mass_stale L))

end Gyre.Unfiltered.Ending
