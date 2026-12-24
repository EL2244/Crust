import Aggregate.Outer.Statement.Decoder

open Finset

namespace Aggregate.Iop.Decoder

instance (N D a m B M : ℕ) : Decidable (Serves N D a m B M) := by unfold Serves; infer_instance
instance (N D a m B M : ℕ) : Decidable (Ledger N D a m B M) := by unfold Ledger; infer_instance

theorem unknowns_le {D : ℕ} (hD : 0 < D) (B : ℕ) {M M' : ℕ} (h : M ≤ M') :
    unknowns D B M ≤ unknowns D (M' / D) M' := by
  unfold unknowns
  rw [← sum_filter_add_sum_filter_not (range (B + 1)) (fun j => j < M' / D + 1)]
  have h0 : ∑ j ∈ (range (B + 1)).filter (fun j => ¬ j < M' / D + 1), (M - D * j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have h1 : M' / D + 1 ≤ j := not_lt.1 (mem_filter.1 hj).2
    have h2 : M' < D * (M' / D + 1) := Nat.lt_mul_div_succ M' hD
    have h3 : D * (M' / D + 1) ≤ D * j := Nat.mul_le_mul_left D h1
    omega
  rw [h0, add_zero]
  refine (sum_le_sum fun j _ => Nat.sub_le_sub_right h (D * j)).trans ?_
  exact sum_le_sum_of_subset fun j hj => mem_range.2 (mem_filter.1 hj).2

def gates (cols N D a m B M : ℕ) : ℕ := cols * products N D a m B M * 2 ^ 15

def RowOk (cols mu : ℕ) (l : Lv) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  c.1 = l.A ∧ Ledger (rowsOf mu l) (degOf mu l) (l.A - 1) c.2.1 c.2.2.1 c.2.2.2.1 ∧
  Serves (rowsOf mu l) (degOf mu l) (l.A - 1) c.2.1 c.2.2.1 c.2.2.2.1 ∧
  (1 ≤ c.2.2.2.2 ∧ c.2.2.2.2 < c.2.1 ∧ 0 < degOf mu l ∧
    unknowns (degOf mu l) (c.2.2.2.2 * (l.A - 1) / degOf mu l) (c.2.2.2.2 * (l.A - 1)) ≤
      conditions (rowsOf mu l) c.2.2.2.2) ∧
  cols ≤ 64 ∧ gates 64 (rowsOf mu l) (degOf mu l) (l.A - 1) c.2.1 c.2.2.1 c.2.2.2.1 ^ 100 < 2 ^ 9481

instance (cols mu : ℕ) (l : Lv) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (RowOk cols mu l c) := by
  unfold RowOk; infer_instance

theorem rows_ok : ∀ pc ∈ pins.zip Levels.classes, ∃ l ∈ pc.2.2.levels.take 1, ∃ c ∈ choices,
    RowOk pc.1.cols pc.2.2.mu l c := by
  decide +kernel

end Aggregate.Iop.Decoder
