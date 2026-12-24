import RecursiveGate.Ends
import LedgerRules.RegistryEndChecked
/-! Every stamp of an accepted chain passed the test on stamps. -/
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace CompiledCircuits.Cfg
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.DerivationTables
open RecursiveGate hiding Asg Rg
theorem _root_.CompiledCircuits.AccX.cy {I P Hs sch Br L Lb Ck Cy ls ch s A Q} (h : AccX I P Hs sch Br L Lb Ck Cy ls ch s A Q) : ∀ q ∈ Q, Cy q.1 q.2 = true := by
  induction h with | nil => nofun | cons _ a i => exact forall_mem_append.2 ⟨forall_mem_map.2 (all_eq_true.1 (Bool.and_eq_true_iff.1 (Option.filter_eq_some_iff.1 a).2).2), i⟩
end CompiledCircuits.Cfg
