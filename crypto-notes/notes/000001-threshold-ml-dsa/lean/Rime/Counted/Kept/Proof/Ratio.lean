import Rime.Counted.Kept.Claim
namespace Rime.Counted.Kept
open Finset
variable (c : ℕ → ℕ) (j : ℕ)
abbrev cell (t n : ℕ) : ℕ := c (220 + 70 * j + (8 + 9 * t + n))
def live (f : ℕ → ℕ) (ℓ : ℕ) : ℕ := ∑ t ∈ range 6, if t = 0 ∨ cell c j t 0 ≤ ℓ ∧ ℓ ≤ cell c j t 1 then f t else 0
def once (t : ℕ) : ℕ := cell c j t 2 + (cell c j t 3 + cell c j t 4 * 100) * 100 + cell c j t 5 * 148000
def again (t : ℕ) : ℕ := cell c j t 6 + cell c j t 7 * 100 + cell c j t 8 * 148000
def front (r : ℕ) : ℕ := let c (n : ℕ) := c (220 + 70 * j + n); c 4 * r + c 5 * 21 + c 6 * 148000 * ((8 * r + c 7) / 1088)
def Good (K : ℕ) : Prop := (20 * (front c j (block j - 1) + once c j 0) ≤ K ∧ 20 * again c j 0 ≤ K) ∧ ∀ t < 6, t ≠ 0 →
  20 * (front c j (min (block j - 1) (cell c j t 1)) + live c j (once c j) (cell c j t 0)) ≤ K ∧ 20 * live c j (again c j) (cell c j t 0) ≤ K
instance {K} : Decidable (Good c j K) := by unfold Good; infer_instance
variable {c j}
theorem front_mono {r r' : ℕ} (h : r ≤ r') : front c j r ≤ front c j r' := by unfold front; dsimp only; gcongr
theorem live_cases (ℓ : ℕ) : (∀ f, live c j f ℓ = f 0) ∨ ∃ t < 6, t ≠ 0 ∧ ℓ ≤ cell c j t 1 ∧ ∀ f, live c j f ℓ ≤ live c j f (cell c j t 0) := by
  by_cases h : ∃ t ∈ (range 6).filter fun t => t ≠ 0 ∧ cell c j t 0 ≤ ℓ ∧ ℓ ≤ cell c j t 1, True
  · obtain ⟨t₀, h₀, -⟩ := h
    obtain ⟨t, ht, most⟩ := exists_max_image _ (fun t => cell c j t 0) ⟨t₀, h₀⟩
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 ht
    refine .inr ⟨t, mem_range.1 h1, h2, h4, fun f => sum_le_sum fun s hs => ?_⟩
    split_ifs with u v
    · exact le_rfl
    · by_cases z : s = 0
      · exact absurd (.inl z) v
      · have u := u.resolve_left z
        exact absurd (.inr ⟨most s (mem_filter.2 ⟨hs, z, u⟩), h3.trans u.2⟩) v
    all_goals exact Nat.zero_le _
  · refine .inl fun f => ?_
    rw [live, sum_eq_single_of_mem 0 (by simp), if_pos (.inl rfl)]
    exact fun s hs z => if_neg fun u => h ⟨s, mem_filter.2 ⟨hs, z, u.resolve_left z⟩, trivial⟩
theorem ends_le {m : ℕ} (hm : m < 2 ^ 21) (r p : ℕ) : ends j c 100 148000 m r p ≤
    front c j r + live c j (once c j) (block j * m + r) + live c j (again c j) (block j * m + r) * (p - 1) := by
  have := Nat.size_le.2 hm
  unfold ends front live
  rw [Nat.add_assoc _ (∑ t ∈ range 6, _), sum_mul, ← sum_add_distrib]
  refine Nat.add_le_add (by dsimp only; gcongr) (sum_le_sum fun t _ => ?_)
  dsimp only
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _
theorem Good.ends {K m r : ℕ} (h : Good c j K) (hm : m < 2 ^ 21) (hr : r < block j) (p : ℕ) : 20 * Kept.ends j c 100 148000 m r p ≤ K * max 1 p := by
  have e := ends_le (c := c) (j := j) hm r p
  have : 20 * (front c j r + live c j (once c j) (block j * m + r)) ≤ K ∧ 20 * live c j (again c j) (block j * m + r) ≤ K := by
    rcases live_cases (c := c) (j := j) (block j * m + r) with u | ⟨t, h1, h2, h3, u⟩
    · have := front_mono (c := c) (j := j) (show r ≤ block j - 1 by omega)
      rw [u, u]; exact ⟨le_trans (by omega) h.1.1, h.1.2⟩
    · have := front_mono (c := c) (j := j) (show r ≤ min (block j - 1) (cell c j t 1) by omega)
      have := u (once c j); have := u (again c j); have := h.2 t h1 h2
      omega
  have f := Nat.mul_le_mul_right (p - 1) this.2
  rw [show max 1 p = 1 + (p - 1) by omega, Nat.mul_add K]
  rw [Nat.mul_assoc] at f; omega
theorem takes_le {m : ℕ} (hm : m < 2 ^ 21) :
    takes j c 148000 m ≤ c (220 + 70 * j + 0) + c (220 + 70 * j + 1) * 21 + c (220 + 70 * j + 2) * 149600 := by
  have := Nat.size_le.2 hm
  unfold takes; dsimp only; gcongr
end Rime.Counted.Kept
