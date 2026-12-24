import Ml87.Common.Regularity.Statement
-- A copy of `Common.Regularity.Proof.Span` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Intervals modulo q -/
noncomputable section
namespace Common.Regularity
open Classical Finset

theorem mem_span {a : ℤ} {n : ℕ} {x : Fq} : x ∈ span a n ↔ ∃ j : ℤ, a ≤ j ∧ j < a + n ∧ x = j := by
  simp only [span, mem_image, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨a + j, by omega, by omega, rfl⟩
  · rintro ⟨j, h0, h1, rfl⟩
    exact ⟨(j - a).toNat, by omega, by congr 1; omega⟩

theorem span_injOn (a : ℤ) {n : ℕ} (hn : n ≤ q) : Set.InjOn (fun j : ℕ => ((a + j : ℤ) : Fq)) (range n) := by
  intro i hi j hj h
  have hi := mem_range.1 hi
  have hj := mem_range.1 hj
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).1 h
  simp only [q, Nat.cast_ofNat] at hk hn
  omega

theorem card_span (a : ℤ) {n : ℕ} (hn : n ≤ q) : #(span a n) = n := by
  rw [span, card_image_of_injOn (span_injOn a hn), card_range]

end Common.Regularity
