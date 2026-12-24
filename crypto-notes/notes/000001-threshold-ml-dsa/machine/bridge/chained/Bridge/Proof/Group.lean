import Moulin.Hits
import Mathlib.Data.List.Nodup
/-! What NoGood and Signed require. -/
namespace Bridge
open Threshold Threshold.Moulin
variable {σ : Type} {W : Moulin.Num → Com} {w : World σ}

theorem few {c : Com} (h : c.Fit) : c.bad.length < c.T := by have := h.2.1; have := h.2.2.2.2; omega
theorem forked (hW : ∀ d, (W d).Fit) (said : ∀ p ∈ w.procs, p.said <+: p.calls) (h : w.NoGood W) :
    ∃ p ∈ w.procs, ∃ q ∈ w.procs, p.who = q.who ∧ p.task.coins = q.task.coins ∧ p.calls ≠ q.calls := by
  obtain ⟨d, L, q, h⟩ := hits W w hW said h
  obtain ⟨i, m, k⟩ : ∃ i ∈ L, i ∉ (W d).bad := Classical.byContradiction fun k => by
    have := q.2.1.length_le_of_subset (l₂ := (W d).bad) fun i m => Classical.byContradiction fun n => k ⟨i, m, n⟩
    have := few (hW d); have := q.1; omega
  obtain ⟨p, a, p', b, c, c', e⟩ := h i m ⟨q.2.2 i m, k⟩
  exact ⟨p, a, p', b, c.trans c'.symm, e⟩
theorem approved {pk M} (h : w.Signed W pk M) : ∃ d, ∃ L : List Nat, L.Nodup ∧ (W d).T ≤ L.length ∧
    ∀ i ∈ L, i < (W d).N ∧ (Honest W (d, i) → ∃ A, i ∈ A ∧ ((d, i), A, pk, M) ∈ w.begun) :=
  let ⟨d, L, q, h⟩ := h
  ⟨d, L, q.2.1, q.1, fun i m => ⟨q.2.2 i m, fun k => ⟨L, m, h i m k⟩⟩⟩

end Bridge
