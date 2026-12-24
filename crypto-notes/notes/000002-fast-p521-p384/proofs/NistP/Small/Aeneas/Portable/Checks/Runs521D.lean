import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Aeneas.Dumps
import NistP.Small.Aeneas.Portable.Rules
/-! # Run 14 of P-521, in the kernel -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace

def_value atoms521_14 : Atoms := gathered (tree Atoms.enter Atoms.recall Lit.portable521 14)
theorem run521_14 : runOk Lit.portable521 14 atoms521_14 = true := by kernel_decide

end NistP.Small.Aeneas.Port
