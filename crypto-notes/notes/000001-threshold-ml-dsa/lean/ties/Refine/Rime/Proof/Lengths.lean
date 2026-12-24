import Rust.Std.Spec
/-! # The loop that tests the length of each key -/
namespace Rust
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow

theorem lengths_loop (keys : Slice (alloc.vec.Vec U8)) (n : ℕ) (body : Span × Bool → Result (ControlFlow (Span × Bool) Bool))
    (hs : ∀ (j : Usize) it it' b, (h : j.val < keys.val.length) → nextOf it = ok (some j, it') →
      body (it, b) ⦃ r => r = cont (it', b && decide (keys.val[j.val].val.length = n)) ⦄)
    (hd : ∀ it it' b, nextOf it = ok (none, it') → body (it, b) = ok (done b)) :
    loop body (⟨0#usize, keys.len⟩, true) ⦃ b => (b ↔ ∀ k ∈ keys.val, k.val.length = n) ⦄ := by
  refine index_loop _ (fun i (b : Bool) => (b ↔ ∀ k ∈ keys.val.take i, k.val.length = n)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' b hj e h
    have hj : j.val < keys.val.length := by simpa using hj
    refine spec_mono (hs j it it' b hj e) fun r hr => ⟨_, hr, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Bool.and_eq_true, h, decide_eq_true_eq]
    simp only [Option.toList_some, List.mem_append, List.mem_singleton]
    exact ⟨fun c k m => m.elim (c.1 k) (· ▸ c.2), fun c => ⟨fun k m => c k (.inl m), c _ (.inr rfl)⟩⟩
  · intro it it' b e h
    rw [hd it it' b e]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem lengths_owned {keys : List (alloc.vec.Vec U8)} {n : ℕ} : (∀ k ∈ keys, k.val.length = n) ↔ ∀ k ∈ owned keys, k.length = n := by
  simp [owned]
end Rust
