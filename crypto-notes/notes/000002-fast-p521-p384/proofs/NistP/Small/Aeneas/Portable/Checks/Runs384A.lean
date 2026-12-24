import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Aeneas.Dumps
import NistP.Small.Aeneas.Portable.Rules
/-! # Runs 0, 2, 12, 3, 4, 8, 9, 11, 13 of P-384, in the kernel -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace

def_value atoms384_0 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable384 0)
theorem run384_0 : runOk Lit.portable384 0 atoms384_0 = true := by kernel_decide
def_value atoms384_2 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable384 2)
theorem run384_2 : runOk Lit.portable384 2 atoms384_2 = true := by kernel_decide
def_value atoms384_12 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable384 12)
theorem run384_12 : runOk Lit.portable384 12 atoms384_12 = true := by kernel_decide
def_value atoms384_3 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable384 3)
theorem run384_3 : runOk Lit.portable384 3 atoms384_3 = true := by kernel_decide
def_value atoms384_4 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable384 4)
theorem run384_4 : runOk Lit.portable384 4 atoms384_4 = true := by kernel_decide
def_value atoms384_8 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable384 8)
theorem run384_8 : runOk Lit.portable384 8 atoms384_8 = true := by kernel_decide
def_value atoms384_9 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable384 9)
theorem run384_9 : runOk Lit.portable384 9 atoms384_9 = true := by kernel_decide
def_value atoms384_11 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable384 11)
theorem run384_11 : runOk Lit.portable384 11 atoms384_11 = true := by kernel_decide
def_value atoms384_13 : Atoms := gathered (tree enterNew Atoms.recall Lit.portable384 13)
theorem run384_13 : runOk Lit.portable384 13 atoms384_13 = true := by kernel_decide

end NistP.Small.Aeneas.Port
