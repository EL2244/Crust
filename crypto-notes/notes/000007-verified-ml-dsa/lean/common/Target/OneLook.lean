import Target.RedDef
import Target.ThinTable
/-! One look-up in the thresholds decides a step of the walk. -/
namespace MlDsa.Target
open Skel
/-- One look-up decides whether a row is live. -/
theorem one_look {τ : Nat → Nat} (h : ∀ i, τ i ≤ τ (i + 1)) (lo n u j : Nat) :
    j < lo + (List.range n).countP (fun i => τ (i + 1) ≤ u) ↔ j < lo ∨ (j - lo < n ∧ τ (j - lo + 1) ≤ u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append]
    have c : (List.range n).countP (fun i => decide (τ (i + 1) ≤ u)) ≤ n := by
      simpa using List.countP_le_length (p := fun i => decide (τ (i + 1) ≤ u)) (l := List.range n)
    by_cases z : τ (n + 1) ≤ u
    · have all : (List.range n).countP (fun i => decide (τ (i + 1) ≤ u)) = n := by
        rw [List.countP_eq_length.2, List.length_range]
        intro i hi
        exact decide_eq_true (Nat.le_trans (Tb.mono h (Nat.succ_le_succ (Nat.le_of_lt (List.mem_range.1 hi)))) z)
      have m : j - lo < n + 1 → τ (j - lo + 1) ≤ u := fun l => Nat.le_trans (Tb.mono h l) z
      simp only [List.countP_singleton, z, decide_true, if_true, all]
      exact ⟨fun l => (Nat.lt_or_ge j lo).imp id fun g => ⟨by omega, m (by omega)⟩, fun l => by omega⟩
    · simp only [List.countP_singleton, z, decide_false, Bool.false_eq_true, if_false, Nat.add_zero, ih]
      refine or_congr_right ⟨fun l => ⟨by omega, l.2⟩, fun l => ⟨?_, l.2⟩⟩
      rcases Nat.lt_or_ge (j - lo) n with g | g
      · exact g
      · have : j - lo = n := by omega
        exact absurd (this ▸ l.2) z
end MlDsa.Target
