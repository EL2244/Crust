import Lean
import Sylvanite.Spec.Par
import Sylvanite.Spec.ParSuites
import Sylvanite.Spec.ParSteps
/-! Trusted. `num(e)` is the numeral whose value is `e`, as in `num(digestBits - 6)`: numerals and constants of Spec/Par* or
Witness/Par under `+ - * / %` of natural numbers. A difference below zero, a zero divisor and a name that is also bound
locally are refused. -/
open Lean Elab Term Meta

syntax (name := numeral) "num(" term ")" : term

def Sylvanite.Par.named (x : Name) : TermElabM Nat := do
  let env ← getEnv
  let c := `Sylvanite.Par ++ x
  let some i := env.getModuleIdxFor? c | throwError "num: {x} is not a parameter"
  let home := [`Sylvanite.Spec.Par, `Sylvanite.Spec.ParSuites, `Sylvanite.Spec.ParSteps, `Sylvanite.Spec.ParShape, `Sylvanite.Witness.Par].contains env.header.moduleNames[i]!
  unless home && x.isAtomic && ((← getLCtx).findFromUserName? x).isNone do throwError "num: {x} is not a parameter"
  let some n := (← getConstInfoDefn c).value.nat? | throwError "num: {x} is not a numeral"
  return n

def Sylvanite.Par.divisor (b : Nat) : TermElabM Nat := if b = 0 then throwError "num: division by zero" else pure b

partial def Sylvanite.Par.value : Term → TermElabM Nat
  | `($n:num) => pure n.getNat
  | `($x:ident) => named x.getId.eraseMacroScopes
  | `(($a)) => value a
  | `($a + $b) => return (← value a) + (← value b)
  | `($a * $b) => return (← value a) * (← value b)
  | `($a / $b) => return (← value a) / (← divisor (← value b))
  | `($a % $b) => return (← value a) % (← divisor (← value b))
  | `($a - $b) => do
    let (a, b) := (← value a, ← value b)
    if a < b then throwError "num: below zero" else return a - b
  | _ => throwError "num: not arithmetic"

@[term_elab numeral] def elabNumeral : TermElab := adaptExpander fun stx =>
  return Syntax.mkNumLit (toString (← Sylvanite.Par.value ⟨stx[1]⟩))
