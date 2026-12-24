import Refine.GlazeSamples.Proof.Tags.Math
/-! # A chunk bars 252 shifts at most -/
noncomputable section
namespace Refine.GlazeSamples.Tags
open Finset Classical
set_option exponentiation.threshold 400

theorem window {k : Kind} (h : k = onP ∨ k = onQ) (r m : ℤ) (u : ℕ) (hu : u < 256) (r0 : 0 ≤ r) (r1 : r < k.cell) (m0 : 0 ≤ m) (m1 : m ≤ 2 ^ (k.cut - 1)) (y : ℤ)
    (hy : r + (k.cell / 256 * u : ℕ) < k.cell ∧ y = r + (k.cell / 256 * u : ℕ) ∨ k.cell ≤ r + (k.cell / 256 * u : ℕ) ∧ y = r + (k.cell / 256 * u : ℕ) - k.cell)
    (bad : y < 47 * 10 ^ 9 + 1024 * m ∨ k.cell - (47 * 10 ^ 9 + 1024 * m) ≤ y) : (u + ((r + (47 * 10 ^ 9 + 1024 * m)) / (k.cell / 256 : ℕ)).toNat) % 256 < 9 := by
  obtain ⟨d, hd⟩ : ∃ d, d = (r + (47 * 10 ^ 9 + 1024 * m)) / (k.cell / 256 : ℕ) := ⟨_, rfl⟩
  rw [← hd]
  have w : 0 ≤ d ∧ (u + d ≤ 8 ∨ 256 ≤ u + d ∧ u + d ≤ 264 ∨ 512 ≤ u + d ∧ u + d ≤ 520) := by
    rcases h with rfl | rfl <;> simp only [Kind.cell, q2_val, GlazeLasting.Q, Moulin.P] at * <;> norm_num at * <;> refine ⟨by omega, ?_⟩ <;>
      rcases hy with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases bad with c | c
    all_goals first | exact .inl (by omega) | exact .inr (.inl ⟨by omega, by omega⟩) | exact .inr (.inr ⟨by omega, by omega⟩)
  clear hd hy bad
  omega
/-- The shifts that one place bars lie among nine in a row, counted modulo 256. -/
theorem barred_nine {k : Kind} (h : k = onP ∨ k = onQ) (x rs : ℤ) (hr : |rs| ≤ 2 ^ (k.cut - 1)) :
    ∃ a : ℕ, ∀ t, ¬ Clear k x rs t → (97 * t % 256 + a) % 256 < 9 := by
  have c := (cells h).2.1
  have a0 := abs_nonneg rs
  have r0 := Int.emod_nonneg (x % Q2) (show (k.cell : ℤ) ≠ 0 by omega); have r1 := Int.emod_lt_of_pos (x % Q2) (show (0 : ℤ) < k.cell by omega)
  refine ⟨((x % Q2 % k.cell + margin rs) / (k.cell / 256 : ℕ)).toNat, fun t ht => ?_⟩
  rw [Clear, (carry h x t).1, not_and_or, not_le, not_lt] at ht
  exact window h _ _ _ (Nat.mod_lt _ (by norm_num)) r0 r1 a0 hr _ (by split; exacts [.inl ⟨‹_›, rfl⟩, .inr ⟨not_lt.1 ‹_›, rfl⟩]) ht
theorem clears : Clears := fun k h n x rs hr v hv => by
  choose a ha using fun w (hw : w < n) => barred_nine h (x w) (rs w) (hr w hw)
  let p (t : ℕ) : Prop := ∀ w < n, w / 28 = v / 28 → Clear k (x w) (rs w) t
  have ex : ∃ t < 255, p t := by
    by_contra no
    push Not at no
    have each (t) (ht : t ∈ range 255) : ∃ y ∈ range 28 ×ˢ range 9, ∃ w, ∃ hw : w < n, w / 28 = v / 28 ∧ y = (w % 28, (97 * t % 256 + a w hw) % 256) := by
      obtain ⟨w, hw, e, bad⟩ : ∃ w < n, w / 28 = v / 28 ∧ ¬ Clear k (x w) (rs w) t := by simpa [p] using no t (mem_range.1 ht)
      exact ⟨_, mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ (by norm_num)), mem_range.2 (ha w hw t bad)⟩, w, hw, e, rfl⟩
    choose! f hf using each
    have := card_le_card_of_injOn f (s := range 255) (t := range 28 ×ˢ range 9) (fun t ht => (hf t ht).1) fun t ht t' ht' e => by
      obtain ⟨w, hw, e1, e2⟩ := (hf t ht).2; obtain ⟨w', hw', e1', e2'⟩ := (hf t' ht').2
      rw [e2, e2', Prod.mk.injEq] at e
      obtain rfl : w = w' := by omega
      have := mem_range.1 (mem_coe.1 ht); have := mem_range.1 (mem_coe.1 ht'); have := e.2
      omega
    simp at this
  obtain ⟨t, ht, pt⟩ := ex
  cases e : (List.range 255).find? fun t => ∀ w < n, w / 28 = v / 28 → Clear k (x w) (rs w) t with
  | none => exact absurd pt (by simpa [p] using List.find?_eq_none.1 e t (by simpa using ht))
  | some s => rw [counter, e]; exact (by simpa [p] using List.find?_some e : p s) v hv rfl

end Refine.GlazeSamples.Tags
