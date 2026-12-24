import MoulinHelped.Witness.OnBytes.UniBase
noncomputable section
namespace MoulinHelped.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
variable {m r : ℕ}

theorem fit_places {x : Shape m} (h : x.Fit) : 3 ≤ x.places.length ∧ x.places.length ≤ 128 :=
  ⟨by have := h.1.1; have := h.1.2.2; omega, h.2.2.1⟩

theorem shapeOf_fit {b : ℕ} (h : m ≤ b ∧ b - m < shapes m r) : (shapeOf m r b).Fit := by
  unfold shapeOf; rw [dif_pos h]; exact ((enum m r).symm _).1.2

theorem size_bounds (b : ℕ) : 3 ≤ size m r b ∧ size m r b ≤ 128 := by
  unfold size
  split_ifs with h
  · omega
  · unfold shapeOf
    split_ifs with h'
    · exact fit_places ((enum m r).symm _).1.2
    · simp

theorem part_lt (b o : ℕ) : part m r b o < 3 := by unfold part; split_ifs <;> omega

theorem len_bounds (b p : ℕ) : 3 ≤ len m r b p ∧ len m r b p ≤ 128 := by
  have := size_bounds (m := m) (r := r) b; unfold len; split_ifs <;> omega

theorem start_len (b p : ℕ) : start m r b p + len m r b p ≤ 256 := by
  have := size_bounds (m := m) (r := r) b; unfold start len; split_ifs <;> omega

theorem in_part (b o : ℕ) (ho : o < 256) :
    start m r b (part m r b o) ≤ o ∧ o < start m r b (part m r b o) + len m r b (part m r b o) := by
  have := size_bounds (m := m) (r := r) b
  unfold part
  split_ifs with h1 h2 <;> simp [start, len] <;> omega

theorem part_at (b p i : ℕ) (hp : p < 3) (hi : i < len m r b p) : part m r b (start m r b p + i) = p := by
  have := size_bounds (m := m) (r := r) b; unfold part start len at *; split_ifs at * <;> omega

theorem mem_on {ρ : ℕ} {j : Party (uniSetup m r)} :
    j ∈ (uniSetup m r).members ρ ↔ j.val / 256 = ρ / 3 ∧ part m r (j.val / 256) (j.val % 256) = ρ % 3 := by
  have := part_lt (m := m) (r := r) (j.val / 256) (j.val % 256)
  rw [Setup.members, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  show 3 * (j.val / 256) + part m r (j.val / 256) (j.val % 256) = ρ ↔ _
  omega

theorem block_lt (j : Party (uniSetup m r)) : j.val / 256 < m + shapes m r := by
  have := j.2; simp only [uniSetup] at this; omega

def seatAt (ρ : ℕ) (hb : ρ / 3 < m + shapes m r) (o : Fin (len m r (ρ / 3) (ρ % 3))) : Party (uniSetup m r) :=
  ⟨256 * (ρ / 3) + start m r (ρ / 3) (ρ % 3) + o, by
    have := start_len (m := m) (r := r) (ρ / 3) (ρ % 3); have := o.2; show _ < 256 * (m + shapes m r); omega⟩

theorem seatAt_div (ρ : ℕ) (hb) (o) : (seatAt (m := m) (r := r) ρ hb o).val / 256 = ρ / 3 := by
  have := start_len (m := m) (r := r) (ρ / 3) (ρ % 3); have := o.2; simp only [seatAt]; omega

theorem seatAt_mod (ρ : ℕ) (hb) (o) : (seatAt (m := m) (r := r) ρ hb o).val % 256 = start m r (ρ / 3) (ρ % 3) + o := by
  have := start_len (m := m) (r := r) (ρ / 3) (ρ % 3); have := o.2; simp only [seatAt]; omega

theorem seatAt_mem (ρ : ℕ) (hb) (o) : seatAt (m := m) (r := r) ρ hb o ∈ (uniSetup m r).members ρ := by
  rw [mem_on, seatAt_div, seatAt_mod]
  exact ⟨rfl, part_at _ _ _ (Nat.mod_lt _ (by norm_num)) o.2⟩

theorem seatAt_inj (ρ : ℕ) (hb) : Injective (seatAt (m := m) (r := r) ρ hb) := by
  intro a b h; have := congrArg Fin.val h; simp only [seatAt] at this; exact Fin.ext (by omega)

theorem on_eq (ρ : ℕ) (hb : ρ / 3 < m + shapes m r) :
    (uniSetup m r).members ρ = (List.ofFn (seatAt (m := m) (r := r) ρ hb)).toFinset := by
  ext j
  simp only [List.mem_toFinset, List.mem_ofFn]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_on.1 h
    have hp := in_part (m := m) (r := r) (j.val / 256) (j.val % 256) (Nat.mod_lt _ (by norm_num))
    rw [h2, h1] at hp
    refine ⟨⟨j.val % 256 - start m r (ρ / 3) (ρ % 3), by omega⟩, Fin.ext ?_⟩
    simp only [seatAt]
    omega
  · rintro ⟨o, rfl⟩; exact seatAt_mem ρ hb o

theorem card_on (ρ : ℕ) (hb : ρ / 3 < m + shapes m r) : #((uniSetup m r).members ρ) = len m r (ρ / 3) (ρ % 3) := by
  rw [on_eq ρ hb, List.toFinset_card_of_nodup ((List.nodup_ofFn).2 (seatAt_inj ρ hb)), List.length_ofFn]

theorem on_empty (ρ : ℕ) (hb : ¬ ρ / 3 < m + shapes m r) : (uniSetup m r).members ρ = ∅ := by
  ext j
  constructor
  · intro h
    have := (mem_on.1 h).1
    have := block_lt j
    omega
  · intro h
    simp at h

theorem sort_on (ρ : ℕ) (hb : ρ / 3 < m + shapes m r) :
    ((uniSetup m r).members ρ).sort (· ≤ ·) = List.ofFn (seatAt (m := m) (r := r) ρ hb) := by
  rw [on_eq ρ hb, List.toFinset_sort _ ((List.nodup_ofFn).2 (seatAt_inj ρ hb)), List.pairwise_ofFn]
  intro a b hab
  rw [Fin.le_iff_val_le_val]
  simp only [seatAt]
  have : a.val < b.val := hab
  omega

end MoulinHelped.ByteMove.Wit
