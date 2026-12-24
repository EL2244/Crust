import MirroredPick.Proof.FormsRows
/-! # The table on eight bits -/
namespace MirroredPick
open Finset

theorem bit_lt (x i : ℕ) : bit x i < 2 := Nat.mod_lt _ (by norm_num)

/-- The low part with a carry stays in the range of its counts, and the row owes the comparison. -/
def lowOk (τ : ℕ) : Bool :=
  (List.range 128).all fun x => (List.range 2).all fun c =>
    decide (weighted (1, 1) τ 5 x + c < (counts (1, 1) τ 5).1 + (counts (1, 1) τ 5).2) &&
      (owes τ (bit x 5) (bit x 6) (weighted (1, 1) τ 5 x + c) == decide (2 * τ + 1 ≤ 2 * x + c))

theorem lows : (List.range 128).all lowOk = true := by decide +kernel

theorem row_spec {τ x c : ℕ} (hτ : τ < 128) (hx : x < 128) (hc : c < 2) :
    ((row τ x + c : ℤ) : ZMod P) ≠ 0 ∧ (IsSquare ((row τ x + c : ℤ) : ZMod P) ↔ 2 * τ + 1 ≤ 2 * x + c) := by
  have l := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 lows τ (List.mem_range.2 hτ)) x
    (List.mem_range.2 hx)) c (List.mem_range.2 hc)
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at l
  have r := has_spec (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (rowOk_of_lt hτ) _
    (List.mem_range.2 (bit_lt x 5))) _ (List.mem_range.2 (bit_lt x 6))) _ (List.mem_range.2 l.1))
  rw [l.2, decide_eq_true_eq] at r
  have e : row τ x + c = (table.getD τ 0).1 + ((weighted (1, 1) τ 5 x + c : ℕ) : ℤ) + (table.getD τ 0).2.1 * (bit x 5 : ℕ) +
      (table.getD τ 0).2.2 * (bit x 6 : ℕ) := by
    unfold row; push_cast; ring
  rwa [e]

theorem table_holds : Table := fun t ht x hx => by
  unfold topForm
  split_ifs with h1 h2
  · exact ⟨three_spec.1, iff_of_false three_spec.2 (by omega)⟩
  · have r := row_spec (τ := t / 2) (x := x / 2) (by omega) (by omega) (bit_lt x 0)
    refine ⟨r.1, r.2.trans ?_⟩
    unfold bit; omega
  · have r := row_spec (τ := t / 2) (x := x / 2) (c := 1) (by omega) (by omega) (by norm_num)
    exact ⟨r.1, r.2.trans (by omega)⟩

end MirroredPick
