import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Aeneas.Dumps
import NistP.Small.Aeneas.Portable.Rules
/-! # Runs 0, 2, 12, 3, 4, 8, 9, 11, 13 of P-521, in the kernel -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace

def_value atoms521_0 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable521 0)
theorem run521_0 : runOk Lit.portable521 0 atoms521_0 = true := by kernel_decide
def_value atoms521_2 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable521 2)
theorem run521_2 : runOk Lit.portable521 2 atoms521_2 = true := by kernel_decide
def_value atoms521_12 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable521 12)
theorem run521_12 : runOk Lit.portable521 12 atoms521_12 = true := by kernel_decide
def_value atoms521_3 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable521 3)
theorem run521_3 : runOk Lit.portable521 3 atoms521_3 = true := by kernel_decide
def_value atoms521_4 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable521 4)
theorem run521_4 : runOk Lit.portable521 4 atoms521_4 = true := by kernel_decide
def_value atoms521_8 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable521 8)
theorem run521_8 : runOk Lit.portable521 8 atoms521_8 = true := by kernel_decide
def_value atoms521_9 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable521 9)
theorem run521_9 : runOk Lit.portable521 9 atoms521_9 = true := by kernel_decide
def_value atoms521_11 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable521 11)
theorem run521_11 : runOk Lit.portable521 11 atoms521_11 = true := by kernel_decide
def_value atoms521_13 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable521 13)
theorem run521_13 : runOk Lit.portable521 13 atoms521_13 = true := by kernel_decide

end NistP.Small.Aeneas.Port
