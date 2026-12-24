import Refine.GlazeSamples.Proof.Tags.Clears
/-! # The counter of a chunk is the least that clears it

The search tries the counters below 255. Applied to rests as Commit leaves them, it gives the least counter of the specification. -/
namespace Refine.GlazeSamples.Tags
open Classical
/-- On short rests the counter of a chunk is the least number that clears all its places. -/
theorem counter_least {k : Kind} (h : k = onP ∨ k = onQ) (n : ℕ) (x rs : ℕ → ℤ) (hr : ∀ v < n, |rs v| ≤ 2 ^ (k.cut - 1)) (j : ℕ) :
    IsLeast {t | ∀ v < n, v / 28 = j → Clear k (x v) (rs v) t} (counter k n x rs j) := by
  refine ⟨fun v hv e => e ▸ clears k h n x rs hr v hv, fun t ht => not_lt.1 fun l => ?_⟩
  unfold counter at l
  cases e : (List.range 255).find? fun t => ∀ v < n, v / 28 = j → Clear k (x v) (rs v) t with
  | none => rw [e] at l; exact absurd (decide_eq_true ht) (List.find?_eq_none.1 e t (List.mem_range.2 l))
  | some s => rw [e] at l; exact absurd (decide_eq_true ht) (by simpa using (List.find?_range_eq_some.1 e).2.2 t l)
end Refine.GlazeSamples.Tags
