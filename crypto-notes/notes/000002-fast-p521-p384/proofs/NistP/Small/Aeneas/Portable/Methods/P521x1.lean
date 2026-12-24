import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Methods.Data
import NistP.Small.Aeneas.Portable.Rules
/-! # The runs of method 1 on P-521, in the kernel -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace

def_value atoms521x1_1 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable521x1 1)
theorem run521x1_1 : runOk Dumps.portable521x1 1 atoms521x1_1 = true := by kernel_decide
def_value atoms521x1_15 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable521x1 15)
theorem run521x1_15 : runOk Dumps.portable521x1 15 atoms521x1_15 = true := by kernel_decide
def_value atoms521x1_16 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable521x1 16)
theorem run521x1_16 : runOk Dumps.portable521x1 16 atoms521x1_16 = true := by kernel_decide
def_value atoms521x1_17 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable521x1 17)
theorem run521x1_17 : runOk Dumps.portable521x1 17 atoms521x1_17 = true := by kernel_decide

end NistP.Small.Aeneas.Port
