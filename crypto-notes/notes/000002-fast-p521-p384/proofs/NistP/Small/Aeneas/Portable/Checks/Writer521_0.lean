import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Aeneas.Dumps
import NistP.Small.Aeneas.Portable.Rules
/-! # The writer of comb 0 of P-521, in the kernel -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace

def_value written521_0 : Atoms := gathered (writerTree Atoms.enter Atoms.recall Lit.portable521 0)
theorem writer521_0 : writerOk Lit.portable521 0 written521_0 = true := writerOk_of (by kernel_decide)

end NistP.Small.Aeneas.Port
