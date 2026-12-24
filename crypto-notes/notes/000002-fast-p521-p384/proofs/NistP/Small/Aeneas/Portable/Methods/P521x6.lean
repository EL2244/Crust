import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Methods.Data
import NistP.Small.Aeneas.Portable.Rules
/-! # The runs of method 6 on P-521, in the kernel -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace

def_value atoms521x6_1 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable521x6 1)
theorem run521x6_1 : runOk Dumps.portable521x6 1 atoms521x6_1 = true := by kernel_decide
def_value atoms521x6_15 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable521x6 15)
theorem run521x6_15 : runOk Dumps.portable521x6 15 atoms521x6_15 = true := by kernel_decide
def_value atoms521x6_16 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable521x6 16)
theorem run521x6_16 : runOk Dumps.portable521x6 16 atoms521x6_16 = true := by kernel_decide
def_value atoms521x6_17 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable521x6 17)
theorem run521x6_17 : runOk Dumps.portable521x6 17 atoms521x6_17 = true := by kernel_decide

end NistP.Small.Aeneas.Port
