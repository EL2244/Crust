import Refine.LargeEngine.Statement.Places
/-! The runs that a holder deals lie in their vector, and the planes of a form. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Places
open Aeneas Aeneas.Std large_engine
open large_engine.base (Ring)
open large_engine.program (Plan Form)

/-- A sum over some of the first k numbers lies under the sum over all of the first n. -/
theorem some_le (p : ℕ → Bool) (f : ℕ → ℕ) {k n : ℕ} (h : k ≤ n) :
    (((List.range k).filter p).map f).sum ≤ ((List.range n).map f).sum :=
  (((List.filter_sublist).trans (List.range_sublist.2 h)).map f).sum_le_sum fun _ _ => Nat.zero_le _
theorem runs_sum (count run k : ℕ) : ((List.range k).map fun k => min run (count - k * run)).sum = min (k * run) count := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.succ_mul]; simp; omega
theorem lt_upTo {a b c : ℕ} (hb : 0 < b) (h : c < upTo a b) : c * b < a := by
  have := (Nat.le_div_iff_mul_le hb).1 h
  rw [Nat.succ_mul] at this; omega
theorem dealtBy_ok {P : Plan} (hP : Formed P) {i : ℕ} (hi : i < P.nodes.val.length) (j : ℕ) : RunsOk (nodeAt P i).count.val (dealtBy P i j) := by
  unfold dealtBy
  split
  · rename_i run e
    have n := (hP.nodes i hi).2.2.2
    simp only [e] at n
    refine ⟨fun y hy => ?_, rfl, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
      have := lt_upTo n.2.2.2.1 (List.mem_range.1 (List.mem_filter.1 hk).1)
      dsimp only; omega
    · dsimp only
      rw [List.map_map]
      exact (some_le _ _ le_rfl).trans ((runs_sum _ _ _).le.trans (min_le_right ..))
  · simp [RunsOk]
theorem form_shape (ρ : Ring) (x : List Vector) (f : Form) (count : ℕ) :
    (form ρ x f count).planes = coords ρ ∧ (form ρ x f count).count = count := by
  unfold form
  cases f.star <;> cases f.linear <;> exact ⟨rfl, rfl⟩

end Refine.LargeEngine.Proof.Places
