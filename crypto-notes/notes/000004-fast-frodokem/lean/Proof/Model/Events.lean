import Proof.Model.Memory

/-! # What a run shows: its loads, stores and jumps -/

namespace FrodoAsm

/-- A load or a store of `n` bytes at `a`, or a jump from `src` to `dst`. -/
inductive trace_event
  | Loads (a : BitVec 64) (n : Nat)
  | Stores (a : BitVec 64) (n : Nat)
  | Jumps (src dst : BitVec 64)
  deriving DecidableEq

export trace_event (Loads Stores Jumps)

/-- Each load among the events `e` is inside a region of `rd`, and each store is inside a region
of `ws`. -/
def trace_within (e : List trace_event) (rd ws : List (BitVec 64 × Nat)) : Prop :=
  (∀ a n, Loads a n ∈ e → ∃ r, r ∈ rd ∧ inside (a, n) r) ∧
    (∀ a n, Stores a n ∈ e → ∃ r, r ∈ ws ∧ inside (a, n) r)

theorem trace_within_append (e1 e2 : List trace_event) (rr wr : List (BitVec 64 × Nat)) :
    trace_within (e1 ++ e2) rr wr ↔ trace_within e1 rr wr ∧ trace_within e2 rr wr := by
  simp only [trace_within, List.mem_append]
  exact ⟨fun ⟨l, s⟩ => ⟨⟨fun a n h => l a n (.inl h), fun a n h => s a n (.inl h)⟩,
      ⟨fun a n h => l a n (.inr h), fun a n h => s a n (.inr h)⟩⟩,
    fun ⟨⟨l1, s1⟩, ⟨l2, s2⟩⟩ =>
      ⟨fun a n h => h.elim (l1 a n) (l2 a n), fun a n h => h.elim (s1 a n) (s2 a n)⟩⟩

end FrodoAsm
