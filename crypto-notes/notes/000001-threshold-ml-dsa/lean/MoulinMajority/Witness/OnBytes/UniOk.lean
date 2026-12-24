import MoulinMajority.Witness.OnBytes.UniOn
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
variable {m r : ℕ}

theorem count_idx {α : Type} [BEq α] [LawfulBEq α] (a : α) : ∀ l : List α, #{i ∈ range l.length | l[i]? = some a} = l.count a
  | [] => by simp
  | b :: l => by
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ', List.count_cons]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
    rw [← Finset.card_filter, count_idx a l]
    simp [beq_iff_eq]

theorem point_eq (j : Party (uniSetup m r)) : (uniSetup m r).point j =
    j.val % 256 - start m r (j.val / 256) (part m r (j.val / 256) (j.val % 256)) + 1 := rfl

theorem home_div (j : Party (uniSetup m r)) : (uniSetup m r).committee j / 3 = j.val / 256 := by
  have := part_lt (m := m) (r := r) (j.val / 256) (j.val % 256)
  show (3 * (j.val / 256) + part m r (j.val / 256) (j.val % 256)) / 3 = _; omega

theorem home_mod (j : Party (uniSetup m r)) : (uniSetup m r).committee j % 3 = part m r (j.val / 256) (j.val % 256) := by
  have := part_lt (m := m) (r := r) (j.val / 256) (j.val % 256)
  show (3 * (j.val / 256) + part m r (j.val / 256) (j.val % 256)) % 3 = _; omega

theorem point_le (j : Party (uniSetup m r)) :
    1 ≤ (uniSetup m r).point j ∧ (uniSetup m r).point j ≤ #((uniSetup m r).members ((uniSetup m r).committee j)) := by
  have hb : (uniSetup m r).committee j / 3 < m + shapes m r := by rw [home_div]; exact block_lt j
  rw [card_on _ hb, home_div, home_mod, point_eq]
  have := in_part (m := m) (r := r) (j.val / 256) (j.val % 256) (Nat.mod_lt _ (by norm_num))
  omega

theorem point_le_128 (j : Party (uniSetup m r)) : (uniSetup m r).point j ≤ 128 := by
  have := (point_le j).2
  have hb : (uniSetup m r).committee j / 3 < m + shapes m r := by rw [home_div]; exact block_lt j
  rw [card_on _ hb] at this
  have := (len_bounds (m := m) (r := r) ((uniSetup m r).committee j / 3) ((uniSetup m r).committee j % 3)).2
  omega

theorem mono_on (ρ : ℕ) : StrictMonoOn (uniSetup m r).point ((uniSetup m r).members ρ) := by
  intro a ha b hb hab
  obtain ⟨a1, a2⟩ := mem_on.1 ha
  obtain ⟨b1, b2⟩ := mem_on.1 hb
  have hlt : a.val < b.val := hab
  rw [a1] at a2
  rw [b1] at b2
  rw [point_eq, point_eq, a1, b1, a2, b2]
  have h3 := in_part (m := m) (r := r) (ρ / 3) (a.val % 256) (Nat.mod_lt _ (by norm_num))
  rw [a2] at h3
  omega

theorem corrupt_part {j : Party (uniSetup m r)} (h : j ∈ (uniSetup m r).corrupt) :
    m ≤ j.val / 256 ∧ j.val % 256 < (shapeOf m r (j.val / 256)).places.length ∧
      part m r (j.val / 256) (j.val % 256) = 0 ∧ (shapeOf m r (j.val / 256)).places[j.val % 256]? = some none := by
  have hc : corrupt m r j.val := (mem_filter.1 h).2
  obtain ⟨h1, h2⟩ := hc
  have hl : j.val % 256 < (shapeOf m r (j.val / 256)).places.length := by
    by_contra hn; rw [List.getElem?_eq_none (by omega)] at h2; exact absurd h2 (by simp)
  refine ⟨h1, hl, ?_, h2⟩
  have hs : size m r (j.val / 256) = (shapeOf m r (j.val / 256)).places.length := by
    unfold size; rw [if_neg (by omega)]
  unfold part; rw [hs, if_pos hl]
end MoulinMajority.ByteMove.Wit
