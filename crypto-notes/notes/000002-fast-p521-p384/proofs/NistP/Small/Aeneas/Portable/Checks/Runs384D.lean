import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Aeneas.Dumps
import NistP.Small.Aeneas.Portable.Rules
/-! # Run 14 of P-384, in the kernel -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace

def_value atoms384_14 : Atoms := gathered (tree Atoms.enter Atoms.recall Lit.portable384 14)
theorem run384_14 : runOk Lit.portable384 14 atoms384_14 = true := by kernel_decide

end NistP.Small.Aeneas.Port
