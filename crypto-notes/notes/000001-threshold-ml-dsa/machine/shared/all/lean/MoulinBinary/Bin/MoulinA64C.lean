import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
import Lang.LogicRefl
/-! The check of tables and entries. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

theorem hashers : data.hooks.map (fun x => srcMoulin.H.lookup x.1) = data.hooks.map fun x => some (hasher x.2.2.1 x.2.2.2) := by kernel_rfl
theorem tabs : (srcMoulin.E ++ srcMoulin.L ++ srcMoulin.H).all (fun x => x.2.tables.all data.tabOk) = true := by decide +kernel
theorem entryInfos : srcMoulin.E.all (fun x => data.entryInfoOk x.2) = true := by decide +kernel
theorem kept : srcMoulin.E.all (fun x => data.keepOk keeps x.2) = true := by decide +kernel
theorem ending : srcMoulin.E.all (fun x => data.endsOk data.wide x.2 || ["j_makee", "j_asm"].contains x.2.head.name) = true := by decide +kernel
theorem places : srcMoulin.E.all (fun x => entries.lookup x.2.head.name == (data.keep keeps x.2.head).map fun g => (g.2.1, g.1.w + g.1.w')) = true := by
  decide +kernel
theorem small : (parts.map (·.1)).sum < 2 ^ 32 ∧ stack < 2 ^ 32 ∧ ∀ x ∈ entries, x.2.2 < 2 ^ 32 := by decide +kernel

end Threshold.Processor.MoulinA64
