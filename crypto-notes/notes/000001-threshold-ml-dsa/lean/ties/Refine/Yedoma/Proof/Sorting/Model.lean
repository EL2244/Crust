import Refine.Yedoma.Proof.Sorting.Lanes
/-! # What a slot of the model selects if no cap is passed -/
noncomputable section
namespace Refine.Yedoma.Proof.Sorting
open Finset
open _root_.ExactSeeds.Sorter _root_.ExactSeeds.Proof.Sorter
variable {T : Layout} {φ : Row} {j : ℕ}

/-- The place of slot j, or 0 if the slot is empty. -/
def spot (T : Layout) (φ : Row) (j : ℕ) : ℕ := if j < ones φ (8 * T.size) then Nat.nth (φ · = 1) j else 0
theorem spot_facts (hN : j < ones φ (8 * T.size)) : spot T φ j < 8 * T.size ∧ φ (spot T φ j) = 1 ∧ ones φ (spot T φ j) = j := by
  rw [spot, if_pos hN]
  rw [ones_eq] at hN
  have hc : ∀ hf : (Set.ofPred (φ · = 1)).Finite, j < hf.toFinset.card := fun hf => hN.trans_le (Nat.count_le_card hf _)
  exact ⟨Nat.nth_lt_of_lt_count hN, Nat.nth_mem j hc, by rw [ones_eq, Nat.count_nth hc]⟩
theorem spot_block (h : 0 < T.size) : spot T φ j / 8 < T.size := by
  by_cases hN : j < ones φ (8 * T.size)
  · have := (spot_facts hN).1; omega
  · rw [spot, if_neg hN]; omega
theorem nu_eq (h : Fine T φ) : T.nu φ j = if j < ones φ (8 * T.size) then 1 else 0 := by
  have := h.le_slots
  rw [Layout.nu, total_good h, above_only]
  split_ifs <;> first | rfl | omega

theorem sel_eq (h : Fine T φ) (hj : j < T.slots) {b : ℕ} (hb : b < T.size) : T.sel φ j b = if b = spot T φ j / 8 then T.nu φ j else 0 := by
  rw [Layout.sel, upto_before h hb.le hj, upto_before h hb hj, nu_eq h]
  by_cases hN : j < ones φ (8 * T.size)
  · obtain ⟨-, h2, h3⟩ := spot_facts hN
    rw [if_pos hN]
    generalize spot T φ j = a at *
    subst h3
    simp only [ones_le_iff h2]
    split_ifs <;> first | omega | decide
  · have hle : ∀ b ≤ T.size, ones φ (8 * b) ≤ j := fun b hb => (ones_mono φ (by omega)).trans (by omega : ones φ (8 * T.size) ≤ j)
    rw [if_pos (hle _ hb.le), if_pos (hle _ hb), add_self, if_neg hN, ite_self]

theorem rank_good (h : Fine T φ) (hN : j < ones φ (8 * T.size)) : let a := spot T φ j
    span φ (8 * (a / 8)) (a % 8) < T.block ∧ T.rank φ j = just (span φ (8 * (a / 8)) (a % 8)) := by
  obtain ⟨ha, hf, h3⟩ := spot_facts hN
  have hnu : T.nu φ j = 1 := by rw [nu_eq h, if_pos hN]
  have hj := hN.trans_le h.le_slots
  generalize spot T φ j = a at *
  subst h3
  have hb : a / 8 < T.size := by omega
  have hsplit : 8 * (a / 8) + a % 8 = a := Nat.div_add_mod a 8
  have hf' : φ (8 * (a / 8) + a % 8) = 1 := by rwa [hsplit]
  have hρ : ones φ a = ones φ (8 * (a / 8)) + span φ (8 * (a / 8)) (a % 8) := by rw [← ones_span, hsplit]
  have hlt : span φ (8 * (a / 8)) (a % 8) < span φ (8 * (a / 8)) 8 := ones_lt _ hf' (by omega)
  have := (leaf_good h hb).1
  refine ⟨by omega, ?_⟩
  rw [Layout.rank, hnu]
  refine fill_only (by omega) fun r _ hr => ?_
  rw [sum_eq_single_of_mem (a / 8) (mem_range.2 hb), rank_term h hb hj, «only»]
  · split_ifs <;> first | omega | rfl
  · intro b hb hne
    rw [rank_term h (mem_range.1 hb) hj, if_neg]
    have h1 := ones_le_iff hf (8 * b)
    have h2 := ones_le_iff hf (8 * (b + 1))
    rw [ones_block] at h2
    omega
theorem rank_empty (h : Fine T φ) (hj : j < T.slots) (hN : ¬ j < ones φ (8 * T.size)) : T.rank φ j = 0 := by
  have hle : ∀ b ≤ T.size, ones φ (8 * b) ≤ j := fun b hb => (ones_mono φ (by omega)).trans (by omega : ones φ (8 * T.size) ≤ j)
  rw [Layout.rank, nu_eq h, if_neg hN]
  refine fill_zero fun r _ hr => sum_eq_zero fun b hb => ?_
  have := hle (b + 1) (mem_range.1 hb)
  rw [ones_block] at this
  rw [rank_term h (mem_range.1 hb) hj, if_neg (by omega)]
theorem place_got (h : Fine T φ) (hj : j < T.slots) (pay : ℕ → Row) :
    T.place φ j = (if j < ones φ (8 * T.size) then bits (spot T φ j) else 0) ∧
    T.got φ pay j = if j < ones φ (8 * T.size) then pay (spot T φ j) else 0 := by
  split_ifs with hN
  · obtain ⟨h1, h2, h3⟩ := spot_facts hN
    have := (slot_good pay h h1 h2).2.2
    rwa [h3] at this
  · exact (slot_empty pay h hj (by omega)).2
/-- Entries above the number of the slot are zero, so the row may be as long as the cap. -/
theorem fill_long (ν : Bit) (cap j : ℕ) (x : Row) : fill ν cap (fun r => if r ≤ j then x r else 0) = fill ν (min cap (j + 1)) x := by
  funext r
  simp only [fill]
  rw [← sum_filter, show filter (· ≤ j) (Ico 1 cap) = Ico 1 (min cap (j + 1)) by ext; simp]
  split_ifs <;> first | rfl | omega
end Refine.Yedoma.Proof.Sorting
