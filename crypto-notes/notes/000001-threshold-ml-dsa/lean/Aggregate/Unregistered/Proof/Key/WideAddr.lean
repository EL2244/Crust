import Aggregate.Unregistered.Statement.Key.WideDefs

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Wide

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ

theorem mem_holders (x a : ℕ) : a ∈ holders x ↔
    (x < 4 ∧ ∃ b < 30, a = 128 * b + 120 + x) ∨
    (4 ≤ x ∧ x < 244 ∧ a = t1At ((x - 4) / 40) ((x - 4) % 40 / 10) ((x - 4) % 10)) ∨
    (244 ≤ x ∧ a = muAt (x - 244)) := by
  unfold holders
  split_ifs with h1 h2
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact Or.inl ⟨h1, b, hb, rfl⟩
    · rintro (⟨-, b, hb, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact ⟨b, hb, rfl⟩
      · omega
      · omega
  · simp only [List.mem_singleton]
    constructor
    · intro h; exact Or.inr (Or.inl ⟨by omega, h2, h⟩)
    · rintro (⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩)
      · omega
      · exact h
      · omega
  · simp only [List.mem_singleton]
    constructor
    · intro h; exact Or.inr (Or.inr ⟨by omega, h⟩)
    · rintro (⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩)
      · omega
      · omega
      · exact h

theorem mem_spread (row : ℕ → W) (p : ℕ × W) : p ∈ spreadRow row ↔
    (∃ x < 252, p.1 ∈ holders x ∧ p.2 = row x) ∨ ∃ b < 30, p.1 = 128 * b + 124 ∧ p.2 = indexWord b := by
  unfold spreadRow
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨x, hx, a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨x, hx, ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl, rfl⟩
  · rintro (⟨x, hx, ha, h2⟩ | ⟨b, hb, h1, h2⟩)
    · exact Or.inl ⟨x, hx, p.1, ha, Prod.ext rfl h2.symm⟩
    · exact Or.inr ⟨b, hb, Prod.ext h1.symm h2.symm⟩

theorem pubWord_eq (row : ℕ → W) (a : ℕ) (v : W) (hmem : (a, v) ∈ spreadRow row)
    (huniq : ∀ p ∈ spreadRow row, p.1 = a → p.2 = v) : pubWord row a = v := by
  unfold pubWord
  cases h : (spreadRow row).find? fun p => decide (p.1 = a) with
  | none => exact absurd (List.find?_eq_none.1 h _ hmem) (by simp)
  | some p =>
    have h1 := List.find?_some h
    exact huniq p (List.mem_of_find?_eq_some h) (by simpa using h1)

theorem pub_rho (row : ℕ → W) (b i : ℕ) (hb : b < 30) (hi : i < 4) : pubWord row (128 * b + 120 + i) = row i := by
  refine pubWord_eq row _ _ ((mem_spread _ _).2 (Or.inl ⟨i, by omega, (mem_holders _ _).2 (Or.inl ⟨hi, b, hb, rfl⟩), rfl⟩))
    fun p hp h => ?_
  rcases (mem_spread _ _).1 hp with ⟨x, hx, ha, h2⟩ | ⟨b', hb', h1, -⟩
  · rw [h, mem_holders] at ha
    have : x = i := by
      simp only [t1At, muAt, lane31] at ha
      rcases ha with ⟨h1, b', hb', h3⟩ | ⟨h1, h3, h4⟩ | ⟨h1, h3⟩ <;> omega
    rw [h2, this]
  · omega

theorem pub_index (row : ℕ → W) (b : ℕ) (hb : b < 30) : pubWord row (128 * b + 124) = indexWord b := by
  refine pubWord_eq row _ _ ((mem_spread _ _).2 (Or.inr ⟨b, hb, rfl, rfl⟩)) fun p hp h => ?_
  rcases (mem_spread _ _).1 hp with ⟨x, hx, ha, -⟩ | ⟨b', hb', h1, h2⟩
  · rw [h, mem_holders] at ha
    simp only [t1At, muAt, lane31] at ha
    rcases ha with ⟨h1, b', hb', h3⟩ | ⟨h1, h3, h4⟩ | ⟨h1, h3⟩ <;> omega
  · have : b' = b := by omega
    rw [h2, this]

theorem pub_t1 (row : ℕ → W) (k y e : ℕ) (hk : k < 6) (hy : y < 4) (he : e < 10) :
    pubWord row (t1At k y e) = row (4 + 40 * k + 10 * y + e) := by
  have e1 : (4 + 40 * k + 10 * y + e - 4) / 40 = k := by omega
  have e2 : (4 + 40 * k + 10 * y + e - 4) % 40 / 10 = y := by omega
  have e3 : (4 + 40 * k + 10 * y + e - 4) % 10 = e := by omega
  refine pubWord_eq row _ _ ((mem_spread _ _).2 (Or.inl ⟨4 + 40 * k + 10 * y + e, by omega,
    (mem_holders _ _).2 (Or.inr (Or.inl ⟨by omega, by omega, by rw [e1, e2, e3]⟩)), rfl⟩)) fun p hp h => ?_
  rcases (mem_spread _ _).1 hp with ⟨x, hx, ha, h2⟩ | ⟨b', hb', h1, -⟩
  · rw [h, mem_holders] at ha
    have : x = 4 + 40 * k + 10 * y + e := by
      simp only [t1At, muAt, lane31] at ha
      rcases ha with ⟨h1, b, hb, h3⟩ | ⟨h1, h3, h4⟩ | ⟨h1, h3⟩
      · omega
      · split_ifs at h4 <;> omega
      · split_ifs at h3 <;> omega
    rw [h2, this]
  · rw [h] at h1
    simp only [t1At, lane31] at h1
    omega

theorem pub_mu (row : ℕ → W) (i : ℕ) (hi : i < 8) : pubWord row (muAt i) = row (244 + i) := by
  refine pubWord_eq row _ _ ((mem_spread _ _).2 (Or.inl ⟨244 + i, by omega,
    (mem_holders _ _).2 (Or.inr (Or.inr ⟨by omega, by rw [Nat.add_sub_cancel_left]⟩)), rfl⟩)) fun p hp h => ?_
  rcases (mem_spread _ _).1 hp with ⟨x, hx, ha, h2⟩ | ⟨b', hb', h1, -⟩
  · rw [h, mem_holders] at ha
    have : x = 244 + i := by
      simp only [t1At, muAt, lane31] at ha
      rcases ha with ⟨h1, b, hb, h3⟩ | ⟨h1, h3, h4⟩ | ⟨h1, h3⟩
      · omega
      · split_ifs at h4 <;> omega
      · omega
    rw [h2, this]
  · rw [h] at h1
    simp only [muAt, lane31] at h1
    omega

theorem mem_pubAt (a : ℕ) : a ∈ pubAt ↔
    (∃ b < 30, ∃ t < 8, a = 128 * b + 120 + t) ∨
    (∃ k < 6, ∃ y < 4, ∃ t, (92 ≤ t ∧ t < 96 ∨ 119 ≤ t ∧ t < 128) ∧ a = lane31 k y t) ∨ ∃ i < 8, a = muAt i := by
  unfold pubAt
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_range'_1]
  constructor
  · rintro ((⟨b, hb, t, ht, rfl⟩ | ⟨x, hx, t, ht, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨b, hb, t, ht, rfl⟩
    · exact Or.inr (Or.inl ⟨x % 6, by omega, x / 6, by omega, t, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
  · rintro (⟨b, hb, t, ht, rfl⟩ | ⟨k, hk, y, hy, t, ht, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inl ⟨b, hb, t, ht, rfl⟩)
    · refine Or.inl (Or.inr ⟨k + 6 * y, by omega, t, by omega, ?_⟩)
      rw [show (k + 6 * y) % 6 = k by omega, show (k + 6 * y) / 6 = y by omega]
    · exact Or.inr ⟨i, hi, rfl⟩

theorem mem_copies (p : ℕ × ℕ) : p ∈ copies ↔
    ∃ k < 6, ∃ y < 4, ∃ e < 23, p = (lane31 k y (96 + e), lane31 (6 + k % 2) (k / 2) (y + 4 * e)) := by
  unfold copies
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, y, hy, e, he, rfl⟩; exact ⟨k, hk, y, hy, e, he, rfl⟩
  · rintro ⟨k, hk, y, hy, e, he, rfl⟩; exact ⟨k, hk, y, hy, e, he, rfl⟩

theorem t1At_mem (k y e : ℕ) (hk : k < 6) (hy : y < 4) (he : e < 10) : t1At k y e ∈ pubAt :=
  (mem_pubAt _).2 (Or.inr (Or.inl ⟨k, hk, y, hy, if e < 4 then 92 + e else 115 + e, by split_ifs <;> omega, rfl⟩))

end Aggregate.Circuit.Unregistered.Wide
