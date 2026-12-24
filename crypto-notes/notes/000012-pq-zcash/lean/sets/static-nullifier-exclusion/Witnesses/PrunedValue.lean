import Witnesses.ValueChains
import DigestLedgerStamps.OneCellStamp
import DigestLedgerStamps.PrunedUpgrades
/-! The chain with value across an upgrade, for the pruned validator, at price 8 and with no items. -/
set_option linter.deprecated false
namespace Link.Witness
open TowerField Leaf ClearedLeafRows
/-- A mint at depth 48 and its spend at depth 57, for c = 5 and c = 8. No exception of spent_once_upgrades occurs, and an accepted action with value opens a leaf. -/
theorem value_upgrade_chain {c} (hc : c ∈ [5, 8]) : ∃ s q l B, QUReach (Up 64 8) c s q l B ∧ ¬ B ∧ ¬ CR C0.G l ∧ (¬ ∃ u, tdQ u ∈ l ∧ ev C0.G (tdQ u) = Z) ∧
    s.c 0 = (root 48, 8) ∧ s.acc = [(75, (root 57, 8), (spec 57 64).tx)] ∧ ∃ o ∈ s.acts, o.2.val = 1000 ∧ lamO C0 o ∈ s.leaves := by
  obtain ⟨s, l, r, a, b, -, -, -, e0, e1⟩ := upgrade_chain
  obtain ⟨q, B, r, n, -⟩ := native_upgrades (C := C0) (Cs := Up 64 8) (c := c) (fun _ => ⟨rfl, rfl⟩) r
  have n : ¬ B := fun z => (n z).elim (Zl_main ..).2 fun ⟨_, _, z⟩ => no_coll_up hc _ z
  have m : ((1, 1), (spec 57 64).a0) ∈ s.acts := by rw [CLed.acts, e1]; exact .head _
  have k := spent_once_upgrades (C := C0) (Cs := Up 64 8) (c := c) (fun _ => ⟨rfl, rfl⟩) (fun _ => env_ok _ 8) (by simp at hc; omega) r
  exact ⟨s, q, l, B, r, n, a, b, e0, e1, _, m, rfl, ((((k.resolve_left n).resolve_left a).resolve_left b).2 _ m).resolve_left (by decide)⟩
end Link.Witness
#print axioms Link.Witness.value_upgrade_chain
