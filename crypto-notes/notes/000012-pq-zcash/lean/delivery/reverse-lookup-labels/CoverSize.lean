import DyadicCover
/-! Lemma 1 of the page: the nodes of the cover are maximal, and there are at most `2h` of them. -/
namespace ReverseLookup
open DyadicCover

private theorem split (l a : ℕ) : 2 * a * 2 ^ l = a * 2 ^ (l + 1) ∧ (2 * a + 1) * 2 ^ l = a * 2 ^ (l + 1) + 2 ^ l ∧
    (2 * a + 1 + 1) * 2 ^ l = a * 2 ^ (l + 1) + 2 * 2 ^ l ∧ (a + 1) * 2 ^ (l + 1) = a * 2 ^ (l + 1) + 2 * 2 ^ l := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cover_outside (lo hi : ℕ) : ∀ l a, hi ≤ a * 2 ^ l ∨ (a + 1) * 2 ^ l ≤ lo → cover lo hi l a = []
  | 0, a, h => by simp only [cover]; rw [if_neg]; simp at h; omega
  | l + 1, a, h => by
      obtain ⟨e1, e2, e3, e4⟩ := split l a
      have hp : 0 < 2 ^ l := by positivity
      unfold cover
      rw [if_neg (by omega), cover_outside lo hi l _ (by omega), cover_outside lo hi l _ (by omega)]; rfl

theorem cover_full (lo hi : ℕ) : ∀ l a, lo ≤ a * 2 ^ l → (a + 1) * 2 ^ l ≤ hi → (cover lo hi l a).length = 1
  | 0, a, h1, h2 => by simp only [cover]; rw [if_pos]; · rfl
                       simp at h1 h2; omega
  | l + 1, a, h1, h2 => by unfold cover; rw [if_pos ⟨h1, h2⟩]; rfl

/-- If the range reaches past one end of the node and is not all of it, there is at most one node per lower level. -/
theorem cover_one_side (lo hi : ℕ) : ∀ l a, lo ≤ a * 2 ^ l ∨ (a + 1) * 2 ^ l ≤ hi →
    ¬(lo ≤ a * 2 ^ l ∧ (a + 1) * 2 ^ l ≤ hi) → (cover lo hi l a).length ≤ l
  | 0, a, _, h2 => by simp only [cover]; rw [if_neg]; · rfl
                      simp at h2 ⊢; omega
  | l + 1, a, h1, h2 => by
      obtain ⟨e1, e2, e3, e4⟩ := split l a
      have hp : 0 < 2 ^ l := by positivity
      unfold cover
      rw [if_neg h2, List.length_append]
      by_cases c1 : lo ≤ 2 * a * 2 ^ l ∧ (2 * a + 1) * 2 ^ l ≤ hi
      · have := cover_full lo hi l _ c1.1 c1.2
        have := cover_one_side lo hi l (2 * a + 1) (by omega) (by omega); omega
      by_cases c2 : lo ≤ (2 * a + 1) * 2 ^ l ∧ (2 * a + 1 + 1) * 2 ^ l ≤ hi
      · have := cover_full lo hi l _ c2.1 c2.2
        have := cover_one_side lo hi l (2 * a) (by omega) c1; omega
      rcases h1 with h1 | h1
      · have := cover_one_side lo hi l (2 * a) (by omega) c1
        rw [cover_outside lo hi l (2 * a + 1) (by omega)]; simp; omega
      · have := cover_one_side lo hi l (2 * a + 1) (by omega) c2
        rw [cover_outside lo hi l (2 * a) (by omega)]; simp; omega

private theorem side_le (lo hi l a : ℕ) (h : lo ≤ a * 2 ^ l ∨ (a + 1) * 2 ^ l ≤ hi) : (cover lo hi l a).length ≤ max l 1 := by
  by_cases c : lo ≤ a * 2 ^ l ∧ (a + 1) * 2 ^ l ≤ hi
  · have := cover_full lo hi l a c.1 c.2; omega
  · have := cover_one_side lo hi l a h c; omega

theorem cover_length (lo hi : ℕ) : ∀ h a, (cover lo hi h a).length ≤ max (2 * h) 1
  | 0, a => by simp only [cover]; split_ifs <;> simp
  | l + 1, a => by
      obtain ⟨e1, e2, e3, e4⟩ := split l a
      unfold cover
      split_ifs with c
      · simp
      rw [List.length_append]
      by_cases c1 : hi ≤ (2 * a + 1) * 2 ^ l
      · have := cover_length lo hi l (2 * a)
        rw [cover_outside lo hi l (2 * a + 1) (by omega)]; simp only [List.length_nil]; omega
      by_cases c2 : (2 * a + 1) * 2 ^ l ≤ lo
      · have := cover_length lo hi l (2 * a + 1)
        rw [cover_outside lo hi l (2 * a) (by omega)]; simp only [List.length_nil]; omega
      have := side_le lo hi l (2 * a) (by omega)
      have := side_le lo hi l (2 * a + 1) (by omega)
      omega

theorem cover_level (lo hi : ℕ) : ∀ l a, ∀ B ∈ cover lo hi l a, B.1 < l ∨ B = (l, a)
  | 0, a, B, hB => by
      unfold cover at hB
      split_ifs at hB <;> simp at hB
      exact .inr hB
  | l + 1, a, B, hB => by
      unfold cover at hB
      split_ifs at hB
      · exact .inr (by simpa using hB)
      · rcases List.mem_append.1 hB with h | h <;> rcases cover_level lo hi l _ B h with g | rfl <;> simp <;> omega

/-- The parent of a node of the cover is not inside the range. -/
theorem cover_maximal (lo hi : ℕ) : ∀ l a, ∀ B ∈ cover lo hi l a, B.1 < l →
    ¬(lo ≤ B.2 / 2 * 2 ^ (B.1 + 1) ∧ (B.2 / 2 + 1) * 2 ^ (B.1 + 1) ≤ hi)
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | l + 1, a, B, hB, h => by
      unfold cover at hB
      split_ifs at hB with c
      · obtain rfl : B = (l + 1, a) := by simpa using hB
        exact absurd h (lt_irrefl _)
      · rcases List.mem_append.1 hB with g | g <;> rcases cover_level lo hi l _ B g with g' | rfl
        · exact cover_maximal lo hi l _ B g g'
        · rwa [show (l, 2 * a).2 / 2 = a by simp]
        · exact cover_maximal lo hi l _ B g g'
        · rwa [show (l, 2 * a + 1).2 / 2 = a by simp; omega]
end ReverseLookup
#print axioms ReverseLookup.cover_length
#print axioms ReverseLookup.cover_maximal
