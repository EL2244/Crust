import NistP.Small.Text.AnyCases
import NistP.Small.Text.AnyLong
/-! # The check that no case is missing -/
namespace NistP.Small.Text
variable [Routines]
open Lean Elab

/-- `all_cases F wide`: for each place, function, listed value and kind of length the theorem on field F is there, without premises, on the text with these numbers. -/
elab "all_cases " f:str wide:num : command => do
  let (env, f, wide) := (← getEnv, f.getString, wide.getNat)
  let space := `NistP.Small.Text ++ .mkSimple (f ++ if wide == 0 then "384" else "521")
  let there (name : String) (head text : Name) (at' : ℕ) (numbers : List ℕ) (short : Option Bool) (a : Option ℕ) : Command.CommandElabM Unit := do
    let t := (← getConstInfo (space ++ .mkSimple name)).type
    let t := if t.isForall && t.bindingName! == `dg then t.bindingBody! else t
    let some src := (t.getAppArgs[at']?.bind (·.constName?)).bind fun p => (env.find? (p ++ `source)).bind (·.value?) | throwError "{name}"
    unless t.isAppOf head && src.isAppOf (space ++ text) && src.getAppArgs.toList.filterMap (·.nat?) == numbers && short.all (src.appArg! == toExpr ·) &&
      a.all (fun a => t.getAppArgs[at' + 1]!.nat? == some a && short.all (t.appArg! == toExpr ·)) do throwError "{name}"
  if f == "C" then
    for k in List.range 8 do for a in List.range 6 do for v in valued wide a 0 0 do there s!"long{a}_{v}_{k}" ``AnswersLong `long 3 [a, branching wide a 0, v, k] none a
    return
  let some (l, e) := [(x86Fields wide, ["Ifma", "Ifma128", "Avx2", "Mulx"]), (a64Fields wide, if wide == 0 then ["Neon", "Words", "Sve"] else ["Neon", "Sve"])].findSome? fun (l, names) => ((names.zip l).lookup f).map (l, ·) | throwError f
  for k in List.range 8 do for a in List.range 6 do for v in e.2.2.flatMap (valued wide a e.2.1) do for short in if a ∈ [2, 3, 4] then [false, true] else [false] do
    there s!"any{a}_{v}_{k}{if short then "_short" else ""}" ``AnswersAny `any 5 [a, branching wide a e.2.1, v, k] short a
  for a in List.range 6 do for o in l do if o.1 != e.1 then for x in choosing o do there s!"other{a}_{x.2}" ``SmallBase.Words.Acts `elsewhere 0 [a, x.1, x.2] none none

end NistP.Small.Text
