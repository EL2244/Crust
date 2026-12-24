import Aggregate.Unregistered.Statement.KeyTable.Ok

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop.Decode

namespace Aggregate.Circuit.Unregistered.KOk

theorem view_slot (l : KInner) {j : ℕ} (hj : j ∈ Ico 16 l.s) : l.view.slot j = j := by
  have h := mem_Ico.1 hj
  unfold InnerStmt.slot
  have : ({i ∈ l.view.bm | i < j} : Finset ℕ) = Ico 16 j := by
    ext i
    simp only [KInner.view, mem_filter, mem_Ico]
    omega
  rw [this, Nat.card_Ico]; omega

theorem rows_a (l : KInner) (π i t u : ℕ) (ht : t < 16) : l.rows π i (37 + t) u = part (l.a i) t u % qHalf π := by
  rw [KInner.rows, if_pos (by omega), Nat.add_sub_cancel_left]
theorem rows_b (l : KInner) (π i t u : ℕ) : l.rows π i (53 + t) u = part (l.b i) t u % qHalf π := by
  rw [KInner.rows, if_neg (by omega), Nat.add_sub_cancel_left]

end Aggregate.Circuit.Unregistered.KOk
