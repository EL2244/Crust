import Isa.Sym.Exec
import NistP.Word.Norm
/-! # Two helpers of the checks on assembly -/
namespace NistP.SmallBase.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

def noAsserts (f : Fn) : Bool := f.body.all fun | .assert _ | .app .. => false | _ => true

/-- The number of steps to the exit (a search). -/
def stepsTo (p : Program) (j : Job) (exit : Val) (most : Nat) : Nat := Id.run do
  let g := j.cfg p
  let some S0 := j.init p | return 0
  let mut (S, G) := (S0, Guard.init j S0)
  for n in [1:most] do
    let some (S', G') := runG g 1 S G | return 0
    (S, G) := (S', G')
    if toVal j.nArg S.rip == exit then return n
  return 0

end NistP.SmallBase.Asm
