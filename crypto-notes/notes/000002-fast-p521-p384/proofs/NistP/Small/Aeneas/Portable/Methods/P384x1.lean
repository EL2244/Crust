import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Methods.Data
import NistP.Small.Aeneas.Portable.Rules
/-! # The runs of method 1 on P-384, in the kernel -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace

def_value atoms384x1_1 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable384x1 1)
theorem run384x1_1 : runOk Dumps.portable384x1 1 atoms384x1_1 = true := by kernel_decide
def_value atoms384x1_15 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable384x1 15)
theorem run384x1_15 : runOk Dumps.portable384x1 15 atoms384x1_15 = true := by kernel_decide
def_value atoms384x1_16 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable384x1 16)
theorem run384x1_16 : runOk Dumps.portable384x1 16 atoms384x1_16 = true := by kernel_decide
def_value atoms384x1_17 : Atoms := gathered (tree Atoms.enter Atoms.recall Dumps.portable384x1 17)
theorem run384x1_17 : runOk Dumps.portable384x1 17 atoms384x1_17 = true := by kernel_decide

end NistP.Small.Aeneas.Port
