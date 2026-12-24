-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.ShapeOnce`.
import MoulinMajority.Adaptive.Static.Proof.Packed.SizePlaces
open MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed
open Classical Finset Shared.Games Moulin.Proof
open MoulinMajority.Check (le_per_mul)
variable {G : Setup} {t : Task G}

theorem start_mono {a b : ℕ} (h : a ≤ b) : start t a ≤ start t b :=
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl h)

theorem cover_cases (r : Broadcast G) {n j : ℕ} (hn : n ∈ Icc 3 11) (hj : j < openedIn t n) :
    (n = 5 ∧ j < polysPerVector t ∧ coverOf t r n j = mixAt t j) ∨
    (((n = 6 ∧ j < polysPerVector t) ∨ (n = 11 ∧ 2 * attemptGroups t ≤ j ∧ j < 244 * attemptGroups t)) ∧
      coverOf t r n j = width t * mixing t + tiedOf t r n j) ∨
    (ahead t n ≤ j ∧ j - ahead t n < zeroed t n ∧
      coverOf t r n j = width t * (mixing t + tied t) + (start t n + (j - ahead t n))) := by
  simp only [Finset.mem_Icc] at hn
  unfold coverOf
  by_cases h1 : n = 5 ∧ j < polysPerVector t
  · exact .inl ⟨h1.1, h1.2, if_pos h1⟩
  rw [if_neg h1]
  by_cases h2 : j < ahead t n ∨ n = 11 ∧ 2 * attemptGroups t ≤ j
  · rw [if_pos h2]
    refine .inr (.inl ⟨?_, rfl⟩)
    unfold ahead at h2
    rcases h2 with h2 | h2
    · split_ifs at h2 with h
      · left; omega
      · omega
    · right
      obtain ⟨rfl, h⟩ := h2
      rw [shown_11] at hj
      exact ⟨rfl, h, hj⟩
  rw [if_neg h2]
  refine .inr (.inr ⟨by omega, ?_, by omega⟩)
  unfold openedIn at hj
  split_ifs at hj with h11
  · subst h11
    have e0 : ahead t 11 = 0 := by simp [ahead]
    rw [e0] at hj h2 ⊢
    rw [zeroed_11] at hj ⊢
    omega
  · omega

variable (F : Facts t)
include F

theorem Facts.once (r : Broadcast G) (h3 : #r.audited = t.audits ∧ r.audited ⊆ range t.candidates) :
    ∀ n ∈ Icc 3 11, ∀ j < openedIn t n, coverOf t r n j < width t * coverDealings t ∧
      ∀ n' ∈ Icc 3 11, ∀ j' < openedIn t n', coverOf t r n j = coverOf t r n' j' → n = n' ∧ j = j' := by
  have hW := F.width_le.1
  obtain ⟨-, -, -, -, ht, -⟩ := F.rests
  have hz : start t 12 ≤ width t * ceilDiv (start t 12) (width t) := le_per_mul _ _ hW
  have hcov : width t * coverDealings t = width t * mixing t + width t * tied t + width t * ceilDiv (start t 12) (width t) := by
    unfold coverDealings; ring
  have hrest : rest t false = width t * mixing t := by simp [rest]
  have h6 := F.tiedOf6 r
  have hs (n : ℕ) (hn : n ∈ Icc 3 11) : start t n + zeroed t n ≤ start t 12 := by
    simp only [Finset.mem_Icc] at hn
    rw [← start_succ t hn.1]; exact start_mono (by omega)
  have sec (n j : ℕ) (hn : n ∈ Icc 3 11) (hj : j < openedIn t n) :
      (n = 5 ∧ j < polysPerVector t ∧ coverOf t r n j = mixAt t j ∧ mixAt t j < width t * mixing t) ∨
      (((n = 6 ∧ j < polysPerVector t) ∨ (n = 11 ∧ 2 * attemptGroups t ≤ j ∧ j < 244 * attemptGroups t)) ∧
        coverOf t r n j = width t * mixing t + tiedOf t r n j ∧ tiedOf t r n j < width t * tied t) ∨
      (width t * mixing t + width t * tied t + start t n ≤ coverOf t r n j ∧
        coverOf t r n j < width t * mixing t + width t * tied t + start t (n + 1) ∧
        coverOf t r n j = width t * mixing t + width t * tied t + start t n + (j - ahead t n) ∧ ahead t n ≤ j) := by
    rcases cover_cases r hn hj with ⟨e5, hB, e⟩ | ⟨hk, e⟩ | ⟨ha, hzr, e⟩
    · exact .inl ⟨e5, hB, e, by rw [← hrest]; exact F.mixAt_lt hB⟩
    · refine .inr (.inl ⟨hk, e, ?_⟩)
      rcases hk with ⟨rfl, _⟩ | ⟨rfl, h2, h244⟩
      · have := h6 j; omega
      · rw [tiedOf11]; omega
    · have := start_succ t (n := n) (by simp at hn; omega)
      have hm : width t * (mixing t + tied t) = width t * mixing t + width t * tied t := by ring
      rw [hm] at e
      exact .inr (.inr ⟨by omega, by omega, by omega, ha⟩)
  intro n hn j hj
  refine ⟨?_, fun n' hn' j' hj' e => ?_⟩
  · have := hs n hn
    have := start_mono (t := t) (show n + 1 ≤ 12 by simp at hn; omega)
    rcases sec n j hn hj with ⟨-, -, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h, -⟩ <;> omega
  have mono (a b : ℕ) (hab : a < b) : start t (a + 1) ≤ start t b := start_mono hab
  rcases sec n j hn hj with ⟨e5, hB, c1, c2⟩ | ⟨hk, c1, c2⟩ | ⟨hl, hu, c1, ha⟩ <;>
    rcases sec n' j' hn' hj' with ⟨e5', hB', c1', c2'⟩ | ⟨hk', c1', c2'⟩ | ⟨hl', hu', c1', ha'⟩
  · subst e5 e5'
    rw [c1, c1'] at e
    exact ⟨rfl, F.mixAt_inj e⟩
  · omega
  · omega
  · omega
  · rw [c1, c1'] at e
    have et : tiedOf t r n j = tiedOf t r n' j' := by omega
    rcases hk with ⟨rfl, hj6⟩ | ⟨rfl, h2, h244⟩ <;> rcases hk' with ⟨rfl, hj6'⟩ | ⟨rfl, h2', h244'⟩
    · exact ⟨rfl, F.tiedOf6_inj h3 hj6 hj6' et⟩
    · rw [tiedOf11] at et; have := h6 j; omega
    · rw [tiedOf11] at et; have := h6 j'; omega
    · rw [tiedOf11, tiedOf11] at et; exact ⟨rfl, by omega⟩
  · omega
  · omega
  · omega
  · rcases lt_trichotomy n n' with hlt | rfl | hgt
    · have := mono n n' hlt; omega
    · exact ⟨rfl, by omega⟩
    · have := mono n' n hgt; omega
end MoulinMajority.Adaptive.Packed
