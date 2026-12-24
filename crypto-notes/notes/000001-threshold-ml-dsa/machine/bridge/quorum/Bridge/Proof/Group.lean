import Moulin.Hits
import Mathlib.Data.List.Nodup
/-! What NoGood and Signed require. -/
namespace Bridge
open Threshold Threshold.Moulin
variable {σ : Type} {W : Moulin.Num → Com} {w : World σ}

theorem few {c : Com} (h : c.Fit) : c.bad.length < c.T := Nat.lt_of_le_of_lt h.2.2.2.2.1 h.2.1
theorem forked (hW : ∀ d, (W d).Fit) (said : ∀ p ∈ w.procs, p.said <+: p.calls) (h : w.NoGood W) :
    ∃ p ∈ w.procs, ∃ q ∈ w.procs, p.who = q.who ∧ p.task.coins = q.task.coins ∧ p.calls ≠ q.calls :=
  let ⟨p, a, q, b, _, c, d⟩ := (needs_honest W w hW).2 said h; ⟨p, a, q, b, c.symm, d⟩
theorem approved {pk M} (h : w.Signed W pk M) : ∃ d, ∃ L : List Nat, L.Nodup ∧ (W d).T ≤ L.length ∧
    ∀ i ∈ L, i < (W d).N ∧ (Honest W (d, i) → ∃ A, i ∈ A ∧ ((d, i), A, pk, M) ∈ w.begun) :=
  let ⟨d, A, L, q, h⟩ := h
  ⟨d, L.filter (· ∈ A), q.2.2.1.filter _, q.2.1, fun i m => have m := List.mem_filter.1 m
    ⟨q.2.2.2 i m.1, fun k => ⟨A, of_decide_eq_true m.2, h i m.1 k⟩⟩⟩

end Bridge
