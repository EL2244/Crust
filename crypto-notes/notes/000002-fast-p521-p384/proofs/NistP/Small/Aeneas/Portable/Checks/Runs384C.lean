import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Aeneas.Dumps
import NistP.Small.Aeneas.Portable.Rules
/-! # Runs 6, 10 of P-384, in the kernel -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace

def_value atoms384_6 : Atoms := gathered (tree Atoms.enter Atoms.recall Lit.portable384 6)
theorem run384_6 : runOk Lit.portable384 6 atoms384_6 = true := by kernel_decide
def_value atoms384_10 : Atoms := gathered (tree Atoms.enter Atoms.recall Lit.portable384 10)
theorem run384_10 : runOk Lit.portable384 10 atoms384_10 = true := by kernel_decide

end NistP.Small.Aeneas.Port
