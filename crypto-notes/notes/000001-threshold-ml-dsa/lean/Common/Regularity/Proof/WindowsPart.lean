import Common.Regularity.Proof.Windows
/-! # The mean of a part of the Fourier sum over a uniform matrix -/
noncomputable section
namespace Common.Regularity.Windows
open Classical Finset _root_.Common.Regularity.Ring _root_.Common.Regularity.Slots
open scoped BigOperators
attribute [local irreducible] ideal slots

theorem mem_freqs {a b : ℕ} {v : Vec 6 Fq} : v ∈ freqs a b ↔ v ≠ 0 ∧ a ≤ #(slots v) ∧ #(slots v) ≤ b := by
  simp only [freqs, mem_filter, mem_erase, mem_univ, and_true]

theorem part_nonneg {a b : ℕ} {psiY psiW : Fq → ℝ} (hY : ∀ x, 0 ≤ psiY x) (hW : ∀ x, 0 ≤ psiW x) (A : Mat) :
    0 ≤ part a b psiY psiW A :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => hW _) (prod_nonneg fun _ _ => hY _)

theorem sum_sets (a b : ℕ) (B : ℕ → ℝ) :
    ∑ J ∈ (univ : Finset (Fin 256)).powerset, (if a ≤ #J ∧ #J ≤ b then B #J else 0) =
      ∑ s ∈ Icc a b, Nat.choose 256 s * B s := by
  rw [sum_powerset_apply_card (fun s => if a ≤ s ∧ s ≤ b then B s else 0), card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul, mul_ite, mul_zero, ← mem_Icc]
  rw [sum_ite_mem]
  refine sum_subset inter_subset_right fun s hs hn => ?_
  have : 256 < s := by
    by_contra h
    exact hn (mem_inter.2 ⟨mem_range.2 (by omega), hs⟩)
  rw [Nat.choose_eq_zero_of_lt this, Nat.cast_zero, zero_mul]

theorem group_le {a b : ℕ} {psiY psiW : Fq → ℝ} {B : ℕ → ℝ} (hY : Shape psiY) (hW : Shape psiW)
    (hB : ∀ J : Finset (Fin 256), a ≤ #J → #J ≤ b → (total psiY J / q ^ #J) ^ 5 * (total psiW J ^ 6 - 1) ≤ B #J)
    (J : Finset (Fin 256)) (U : Finset (Vec 6 Fq))
    (hU : ∀ v ∈ U, (v ≠ 0 ∧ a ≤ #(slots v) ∧ #(slots v) ≤ b) ∧ slots v = J) :
    ∑ v ∈ U, (∏ k, psiW (v k)) * (total psiY (slots v) / q ^ #(slots v)) ^ 5 ≤
      if a ≤ #J ∧ #J ≤ b then B #J else 0 := by
  split_ifs with h
  · rw [sum_congr rfl fun v hv => by rw [(hU v hv).2], ← sum_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (sum_slots_le hW J U fun v hv => ⟨(hU v hv).1.1, (hU v hv).2⟩)
      (pow_nonneg (div_nonneg (total_nonneg hY J) (by positivity)) 5)).trans (hB J h.1 h.2)
  · exact (sum_eq_zero fun v hv => absurd ((hU v hv).2 ▸ (hU v hv).1.2) h).le

theorem groups_le {a b : ℕ} {psiY psiW : Fq → ℝ} {B : ℕ → ℝ} (hY : Shape psiY) (hW : Shape psiW)
    (hB : ∀ J : Finset (Fin 256), a ≤ #J → #J ≤ b → (total psiY J / q ^ #J) ^ 5 * (total psiW J ^ 6 - 1) ≤ B #J)
    (U : Finset (Vec 6 Fq)) (hU : ∀ v ∈ U, v ≠ 0 ∧ a ≤ #(slots v) ∧ #(slots v) ≤ b) :
    ∑ v ∈ U, (∏ k, psiW (v k)) * (total psiY (slots v) / q ^ #(slots v)) ^ 5 ≤
      ∑ s ∈ Icc a b, Nat.choose 256 s * B s := by
  rw [← sum_sets, ← sum_fiberwise_of_maps_to (g := slots) fun v _ => mem_powerset.2 (subset_univ (slots v))]
  exact sum_le_sum fun J _ => group_le hY hW hB J _ fun v hv => ⟨hU v (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩

theorem partMean : PartMean := by
  intro a b psiY psiW B hY hW _ hB
  simp only [part]
  rw [expect_sum_comm]
  simp only [← mul_expect, expect_adj]
  exact groups_le hY hW hB _ fun _ => mem_freqs.1

end Common.Regularity.Windows
