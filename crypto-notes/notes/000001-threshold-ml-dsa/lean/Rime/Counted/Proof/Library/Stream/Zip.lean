import Cost.Proof.LogicParts
import Quantum.Proof.BuiltOwn
import Rime.Counted.Proof.Library.Absorb.Base
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
namespace Cost.Circuit.Lazy
open Cost.Val Cost.Circuit.Ab
variable {d e x y : Need} {c m m' w k : ℕ}

def lowIf (c m : ℕ) : Need := if c ≤ 1 then .none else .low m
theorem union_none (d : Need) : d.union .none = d := by cases d <;> rfl
theorem two_fst : (Need.two c (.low m) y).fst = lowIf c m := by unfold Need.two lowIf; split_ifs <;> rfl
theorem two_snd : (Need.two c x (.low m)).snd = lowIf c m := by unfold Need.two lowIf; split_ifs <;> rfl

end Cost.Circuit.Lazy
