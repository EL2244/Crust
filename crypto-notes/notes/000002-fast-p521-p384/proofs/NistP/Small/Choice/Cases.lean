import NistP.Small.Choice.Sound
import NistP.Small.Whole.Cases
/-! # The check that no case is missing -/
namespace NistP.Small.Text.Choice
open Lean Elab

/-- `all_wrong F wide`: for each value of `cases_cover` and each class of `routed_cover`, place and kind of length the theorem on field F is there, without premises, on the text with these numbers and for the word of the class. -/
elab "all_wrong " f:str wide:num : command => do
  let (env, f, wide) := (← getEnv, f.getString, wide.getNat)
  let here := `NistP.Small.Text ++ .mkSimple (f ++ if wide == 0 then "384" else "521")
  let some e := [(x86Fields wide, ["Ifma", "Ifma128", "Avx2", "Mulx"]), (a64Fields wide, if wide == 0 then ["Neon", "Words", "Sve"] else ["Neon", "Sve"])].findSome? fun (l, names) => (names.zip l).lookup f | throwError f
  for (x, tuned) in ((e.2.2.flatMap (valued wide 4 e.2.1)).map fun v => ((branching wide 4 e.2.1, v), false)) ++ (routed e.1).map (·, true) do for k in List.range 8 do for short in [false, true] do
    let name := here.str s!"wrong4_{x.2}_{k}{if short then "_short" else ""}"
    let t := (← getConstInfo name).type
    let t := if t.isForall && t.bindingName! == `dg then t.bindingBody! else t
    let some src := (t.getAppArgs[5]?.bind (·.constName?)).bind fun p => (env.find? (p ++ `source)).bind (·.value?) | throwError "{name}"
    unless t.isAppOf ``Wrong && src.isAppOf (here ++ `wrong) && src.getAppArgs.toList.filterMap (·.nat?) == [x.1, x.2, k] && src.appArg! == toExpr short && t.getAppArgs[6]! == toExpr short &&
      if tuned then (t.appArg!.find? (· == mkApp (mkConst (here ++ `Tuned.head)) (toExpr x.2))).isSome else t.appArg!.nat? == some 0 do throwError "{name}"

end NistP.Small.Text.Choice
