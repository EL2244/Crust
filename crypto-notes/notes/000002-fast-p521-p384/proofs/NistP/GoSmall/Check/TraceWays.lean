import NistP.GoSmall.Check.TraceSteps
import NistP.GoSmall.Check.TraceExpect
/-! # The shortcuts of the two curves (not trusted) -/
namespace NistP.GoSmall.Trace
open Lean Meta Elab

/-- The body of the function, with the fields of arguments that are written out taken from them. -/
elab "opened% " e:term : term => do
  let e ← instantiateMVars (← Term.elabTerm e none <* Term.synthesizeSyntheticMVarsNoPostponing)
  let some b ← unfoldDefinition? e (ignoreTransparency := true) | throwError "cannot unfold"
  Meta.transform b (post := fun x => do
    let .const f _ := x.getAppFn | return .done x
    let some p := (← getEnv).getProjectionFnInfo? f | return .done x
    if x.getAppNumArgs == p.numParams + 1 && x.appArg!.isAppOf p.ctorName then return .done (x.appArg!.getArg! (p.numParams + p.i)) else return .done x)

namespace Forms
variable (F : Forms)
def opened (known : List Nat → Nat) (name : String) (args : List Arg) (first count : Nat) : Option Act := opened% F.act known ⟨name, args, first, count⟩

def opOf (name : String) : Nat :=
  if name = "element" ++ F.name ++ ".mul" then 1 else if name = "element" ++ F.name ++ ".add" then 2
  else if name = "element" ++ F.name ++ ".sub" then 3 else if name = "element" ++ F.name ++ ".sqr" then 4 else 0
def apart (z x : Nat) : Bool := Nat.beq z x || (Nat.ble (z + F.words) x || Nat.ble (x + F.words) z)
def weight (c : Nat) : Nat := bif Nat.blt c 16 then c else 1

def quick (known : Nat → Nat) (name : String) : List Arg → Option Quick
  | [.cell z, .cell x, .cell y] =>
    let o := F.opOf name
    bif F.apart z x && F.apart z y then
      bif Nat.beq o 1 || Nat.beq o 3 then some ⟨o, F.words, (z, 1), (x, F.heaviest), (y, F.heaviest)⟩
      else bif Nat.beq o 2 then
        bif Nat.beq F.heaviest 1 then some ⟨2, F.words, (z, 1), (x, 1), (y, 1)⟩
        else bif Nat.ble (weight (known x) + weight (known y)) F.heaviest then
          some ⟨2, F.words, (z, weight (known x) + weight (known y)), (x, weight (known x)), (y, weight (known y))⟩ else none
      else none
    else none
  | [.cell z, .cell x] => bif Nat.beq (F.opOf name) 4 && F.apart z x then some ⟨1, F.words, (z, 1), (x, F.heaviest), (x, F.heaviest)⟩ else none
  | _ => none

def lost (name : String) : List Arg → Option (Nat × Nat)
  | [.cells a n, .int _] => if name = "lent" then some (a, n) else none
  | _ => none

def ways : Ways := { F.layout with opened := F.opened, quick := F.quick, wide := lost, free }
end Forms

end NistP.GoSmall.Trace
