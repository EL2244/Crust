import LowerBounds.Reject.Masked.Rows.Proof.AnyJoin
/-! # The normal tail at five cuts -/
noncomputable section
namespace LowerBounds.Reject.Masked.Rows.Cell
open Real Finset
open LowerBounds.Reject.Masked.Counts LowerBounds.Reject.Masked.Counts.Cells

theorem tail_a : 1 / tail 7.3 ≤ 6952230000000 :=
  inv_tail_le (E := 373170099999.999938964844) (by norm_num) (exp_le_of 26 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num)

theorem depth_a : ∀ κ, 0 < κ → κ ≤ 4 → 7.423391 ≤ depth 7.3 κ := fun _ h0 h4 =>
  depth_ge (by norm_num) h0 h4 (by norm_num) (by norm_num)

theorem tail_b : 1 / tail 7.7 ≤ 147033000000000 :=
  inv_tail_le (E := 7495321000000) (by norm_num) (exp_le_of 29 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num)

theorem depth_b : ∀ κ, 0 < κ → κ ≤ 4 → 7.818462 ≤ depth 7.7 κ := fun _ h0 h4 =>
  depth_ge (by norm_num) h0 h4 (by norm_num) (by norm_num)

theorem tail_c : 1 / tail 7.8 ≤ 323164000000000 :=
  inv_tail_le (E := 16269290000000) (by norm_num) (exp_le_of 30 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num)

theorem depth_c : ∀ κ, 0 < κ → κ ≤ 4 → 7.917268 ≤ depth 7.8 κ := fun _ h0 h4 =>
  depth_ge (by norm_num) h0 h4 (by norm_num) (by norm_num)

theorem tail_d : 1 / tail 7.95 ≤ 1072650000000000 :=
  inv_tail_le (E := 53012560000000) (by norm_num) (exp_le_of 31 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num)

theorem depth_d : ∀ κ, 0 < κ → κ ≤ 4 → 8.065509 ≤ depth 7.95 κ := fun _ h0 h4 =>
  depth_ge (by norm_num) h0 h4 (by norm_num) (by norm_num)

theorem tail_e : 1 / tail 8 ≤ 1607480000000000 :=
  inv_tail_le (E := 78962970000000) (by norm_num) (exp_le_of 32 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num)

theorem depth_e : ∀ κ, 0 < κ → κ ≤ 4 → 8.11493 ≤ depth 8 κ := fun _ h0 h4 =>
  depth_ge (by norm_num) h0 h4 (by norm_num) (by norm_num)


end LowerBounds.Reject.Masked.Rows.Cell
