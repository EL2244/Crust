import Refine.MoulinMajorityFull.Proof.PackedSumsNat
open MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open MoulinMajority MoulinMajority.Packed

theorem range_filter_blocks {w : ℕ} (hw : 0 < w) (c : ℕ) (P : ℕ → Bool) :
    (List.range c).filter (fun e => P (e / w)) =
      ((List.range (ceilDiv c w)).filter P).flatMap (fun g => (List.range (servedN w c g)).map (fun r => g * w + r)) := by
  have hs : ∀ g, servedN w c g ≤ w := fun g => by unfold servedN; split_ifs <;> omega
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact (List.pairwise_lt_range).filter _
  · rw [List.pairwise_flatMap]
    refine ⟨fun g _ => ?_, ?_⟩
    · rw [List.pairwise_map]; exact (List.pairwise_lt_range).imp fun h => by omega
    · refine ((List.pairwise_lt_range (n := ceilDiv c w)).filter _).imp fun {a b} hab => ?_
      intro x hx y hy
      simp only [List.mem_map, List.mem_range] at hx hy
      obtain ⟨r, hr, rfl⟩ := hx; obtain ⟨r', -, rfl⟩ := hy
      have := hs a
      have : a * w + w ≤ b * w := by have := Nat.mul_le_mul_right w (show a + 1 ≤ b by omega); rw [Nat.add_mul, Nat.one_mul] at this; exact this
      omega
  · intro e
    simp only [List.mem_filter, List.mem_range, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨he, hp⟩
      refine ⟨e / w, ⟨?_, hp⟩, e % w, ?_, ?_⟩
      · rw [per_def]; exact (Nat.div_lt_iff_lt_mul hw).2 (by have := Nat.lt_div_mul_add (a := c + w - 1) hw; omega)
      · have h1 := Nat.mod_lt e hw; have h2 := Nat.div_add_mod' e w
        unfold servedN; split_ifs <;> omega
      · rw [Nat.mul_comm]; exact Nat.div_add_mod e w
    · rintro ⟨g, ⟨hg, hp⟩, r, hr, rfl⟩
      have hrw : r < w := lt_of_lt_of_le hr (hs g)
      have hdiv : (g * w + r) / w = g := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hrw, Nat.zero_add]
      refine ⟨?_, by rw [hdiv]; exact hp⟩
      unfold servedN at hr; split_ifs at hr <;> omega

theorem blocks_getD {w : ℕ} (s : ℕ → ℕ) : ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ {g r : ℕ}, g ∈ l → r < s g →
    (l.flatMap (fun g => (List.range (s g)).map (fun r => g * w + r))).getD (((l.filter (· < g)).map s).sum + r) 0 = g * w + r
  | [], _, _, _, hg, _ => by simp at hg
  | a :: l, hl, g, r, hg, hr => by
    rw [List.pairwise_cons] at hl
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 hg with rfl | hg'
    · have : (l.filter (· < g)) = [] := List.filter_eq_nil_iff.2 fun x hx => by have := hl.1 x hx; simp; omega
      simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, if_false, this, List.map_nil, List.sum_nil,
        Nat.zero_add]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hr)]
      simp [hr]
    · have hag : a < g := hl.1 g hg'
      simp only [List.filter_cons, hag, decide_true, if_true, List.map_cons, List.sum_cons]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), ← List.getD_eq_getElem?_getD]
      simp only [List.length_map, List.length_range]
      rw [show s a + ((l.filter (· < g)).map s).sum + r - s a = ((l.filter (· < g)).map s).sum + r by omega]
      exact blocks_getD s l hl.2 hg' hr

theorem blocks_lt {w : ℕ} (s : ℕ → ℕ) : ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ {g r : ℕ}, g ∈ l → r < s g →
    ((l.filter (· < g)).map s).sum + r < (l.flatMap (fun g => (List.range (s g)).map (fun r => g * w + r))).length
  | [], _, _, _, hg, _ => by simp at hg
  | a :: l, hl, g, r, hg, hr => by
    rw [List.pairwise_cons] at hl
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range]
    rcases List.mem_cons.1 hg with rfl | hg'
    · have : (l.filter (· < g)) = [] := List.filter_eq_nil_iff.2 fun x hx => by have := hl.1 x hx; simp; omega
      simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, if_false, this, List.map_nil, List.sum_nil]
      omega
    · have hag : a < g := hl.1 g hg'
      simp only [List.filter_cons, hag, decide_true, if_true, List.map_cons, List.sum_cons]
      have := blocks_lt (w := w) s l hl.2 hg' hr
      omega
end Refine.MoulinMajorityFull.Packed
