import RecursiveNode.AnyChainIdEnds
import ListChild.JoinWitnessOwnDecode
/-! The calls of any table of the service child lie in their encoders' domains. -/
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.RecursiveRows List
theorem wid_j (t : ChildRowRelation.Tab) (o i) : LedgerRules.ChainCircuits.Row.Wid o (t.row i) := by
  have a : ∀ x m : UInt64, (x &&& m).toNat ≤ m.toNat := fun x m => UInt64.toNat_and .. ▸ Nat.and_le_right
  exact ⟨Nat.lt_succ_of_le (a _ 0xffffff), Nat.lt_succ_of_le (a _ 0xffffff), Nat.lt_succ_of_le (a _ 0xff)⟩
theorem calls_j {c : Cfg} {h : c.ts = 1} (t : ChildRowRelation.Tab) : t.calls (oj h) ⊆ wf (t.calls (oj h)) := fun y m => by
  obtain ⟨i, -, u⟩ := mem_flatMap.1 m
  split at u
  · obtain rfl | u := mem_cons.1 u; exact wf_pl m (by decide : Pl 1045)
    exact wf_Q (l := [y]) (forall_mem_singleton.2 (rows_wf (h := h) (rs := [t.row i]) (forall_mem_singleton.2 (wid_j t _ i)) y (by rw [rowsC, flatMap_singleton]; exact u))) (cons_subset.2 ⟨m, nofun⟩) (.head _)
  · cases u
end CompiledCircuits.Cfg
#print axioms CompiledCircuits.Cfg.calls_j
