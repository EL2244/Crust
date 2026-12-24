import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Aeneas.Dumps
import NistP.Small.Aeneas.Portable.Rules
/-! # The writer of comb 1 of P-521, in the kernel -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace

def_value written521_1 : Atoms := gathered (writerTree Atoms.enter Atoms.recall Lit.portable521 1)
theorem writer521_1 : writerOk Lit.portable521 1 written521_1 = true := writerOk_of (by kernel_decide)

end NistP.Small.Aeneas.Port
