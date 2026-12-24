import OnBinary.Bin.BinX64Data
import OnBinary.Src
import OnBinary.Kit
import Lang.LogicRefl
/-! The check of tables and entries. -/
open MlDsa MlDsa.Processor MlDsa.Processor.BinX64
namespace Small.BinX64
open Lang

theorem hashers : data.hooks.map (fun x => srcBin.H.lookup x.1) = data.hooks.map fun x => some (hasher x.2.2.1 x.2.2.2) := by kernel_rfl
theorem tabs : (srcBin.E ++ srcBin.L ++ srcBin.H).all (fun x => x.2.tables.all data.tabOk) = true := by decide +kernel
theorem gates : srcBin.E.all (fun x => data.gateOk x.2) = true := by decide +kernel
theorem places : srcBin.E.all (fun x => entries.lookup x.2.head.name == (data.gate x.2.head).map fun g => (g.2.1, g.1.w + g.1.w')) = true := by
  decide +kernel
theorem small : (parts.map (·.1)).sum < 2 ^ 32 ∧ stack < 2 ^ 32 ∧ ∀ x ∈ entries, x.2.2 < 2 ^ 32 := by decide +kernel

end Small.BinX64
