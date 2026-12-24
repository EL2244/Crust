import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Methods.Data
import NistP.Small.Aeneas.Portable.Rules
/-! # The runs of method 9 on P-521, in the kernel -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace

def_value atoms521x9_1 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable521x9 1)
theorem run521x9_1 : runOk Dumps.portable521x9 1 atoms521x9_1 = true := by kernel_decide
def_value atoms521x9_15 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable521x9 15)
theorem run521x9_15 : runOk Dumps.portable521x9 15 atoms521x9_15 = true := by kernel_decide
def_value atoms521x9_16 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable521x9 16)
theorem run521x9_16 : runOk Dumps.portable521x9 16 atoms521x9_16 = true := by kernel_decide
def_value atoms521x9_17 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable521x9 17)
theorem run521x9_17 : runOk Dumps.portable521x9 17 atoms521x9_17 = true := by kernel_decide

end NistP.Small.Aeneas.Port
