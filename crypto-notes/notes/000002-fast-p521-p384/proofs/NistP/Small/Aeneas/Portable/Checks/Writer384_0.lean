import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Aeneas.Dumps
import NistP.Small.Aeneas.Portable.Rules
/-! # The writer of comb 0 of P-384, in the kernel -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace

def_value written384_0 : Atoms := gathered (writerTree Atoms.enter Atoms.recall Lit.portable384 0)
theorem writer384_0 : writerOk Lit.portable384 0 written384_0 = true := writerOk_of (by kernel_decide)

end NistP.Small.Aeneas.Port
