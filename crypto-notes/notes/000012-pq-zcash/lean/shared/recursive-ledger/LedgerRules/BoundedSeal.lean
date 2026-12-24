import LedgerRules.BoundedTop
import LedgerRules.MaskedSeal
/-! The bounded seal: one run, and its claim stated directly. -/
namespace TowerProofs.ByteImages.FTwoLanes
open SliceQuantum TL Leaf
/-- a marked tail passes on one run only -/
theorem blockP_one {I : Im} {p C t u b} (r : (I.blockP p C (tailU t u) b).run GSeal.ImagePinning.gB = true) : C.length ≤ I.big * b.length ∧ C.length ≤ I.big :=
  have ⟨l, _⟩ := GSeal.ImagePinning.gd_ok (r ▸ GSeal.ImagePinning.run_runs GSeal.ImagePinning.gB _); ⟨l.1, l.2 (by simp [tailU, ← List.append_assoc])⟩
theorem claimX_bound {I : Im} {C t : List Dg} {u b v s} (l : C.length ≤ I.big * b.length ∧ C.length ≤ I.big) (n : C.length = 2 * u.length) (c : ∀ e ∈ I.runs C (tailU t u) b, Im.claimX v s e) {J y} (m : C[J]? = some y) :
    if J % 2 = 0 then ∃ A ∈ t.take (u.getD (J / 2) 0 + 1), v y A else s y := by
  have k := (List.getElem?_eq_some_iff.1 m).1
  obtain _ | ⟨x, b⟩ := b; · have := l.1; rw [List.length_nil, mul_zero] at this; omega
  have := c _ (.head _)
  simp only [Im.claimX, mul_zero, List.drop_zero, List.take_of_length_le l.2, List.length_append, Nat.add_sub_cancel] at this
  have := this J k y ((List.getElem?_append_left k).trans m)
  split_ifs at this ⊢ with e; swap; exact this
  rw [show J = 2 * (J / 2) by omega, tabU_tail n (by omega)] at this
  exact this.imp fun _ a => ⟨List.take_subset_take_left _ (Nat.succ_le_succ (Nat.mod_le ..)) a.1, a.2⟩
end TowerProofs.ByteImages.FTwoLanes
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe List
open TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
theorem stmM_eq (M q) : ((stmM M q).list true).map encW = (q.1.flatMap fun c => [encW c.1.1, encW c.1.2.2]) ∧ (stmM M q).table.map encW = tailU ((fillT M q.2).map encW) (q.1.map (·.2 - 1)) := by
  simp only [stmM, StmTop.list, tailU, map_append, map_map, flatMap_map, map_flatMap, map_cons, map_nil, if_true, show encW ∘ decW = id from rfl, map_id]; exact ⟨trivial, rfl⟩
/-- what a compact seal that passes owes: an anchor among the first c.2 -/
theorem hasUQ {J : Im} {cut p v s M q ev} (z : ∀ c ∈ q.1, 0 < c.2) (k : stampQ J cut p (stmM M q, ev) = true) (o : ∀ e ∈ obsQ J cut (stmM M q, ev), Im.claimX v s e) :
    ∀ c ∈ q.1, s (encW c.1.2.2) ∧ ∃ a ∈ q.2.take c.2, v (encW c.1.1) (encW a) := fun c m => by
  simp only [stampQ, obsQ, stmM_eq] at k o
  obtain ⟨j, u, a, b⟩ := two_at (f := fun c : (W4 × W4 × W4) × ℕ => encW c.1.1) (g := fun c => encW c.1.2.2) m
  have y := fun i w => @claimX_bound _ _ _ _ _ _ _ (blockP_one k) (by simp [length_flatMap, mul_comm]) o i w
  obtain ⟨_, i, x⟩ := (if_pos (Nat.mul_mod_right ..)).mp (y _ _ a)
  rw [Nat.mul_div_cancel_left _ two_pos, show (q.1.map (·.2 - 1)).getD j 0 + 1 = c.2 by have := z c m; simp [u]; omega, ← map_take] at i
  obtain ⟨A, h, rfl⟩ := mem_map.1 i
  exact ⟨(if_neg (by omega)).mp (y _ _ b), A, fillT_mem (z c m) h, x⟩
#print axioms hasUQ
end CompiledCircuits
