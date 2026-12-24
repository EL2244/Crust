import NistP.Small.Whole.Cases
import NistP.Small.Text.AnyForget
/-! # The check that no case of left* is missing -/
namespace NistP.Small.Text
open Lean Elab

/-- `all_left F wide`: for each place, function on secrets, kind of length and case of `cases_cover` and `routed_cover` the two theorems on what field F leaves are there, on the text with these numbers, with no premise but Obeys and Leaves, and with no other cells left out than the memory of the machine (none, if blank). -/
elab "all_left " f:str wide:num : command => do
  let (env, f, wide) := (← getEnv, f.getString, wide.getNat)
  let space := `NistP.Small.Text ++ .mkSimple (f ++ if wide == 0 then "384" else "521")
  let some e := [(x86Fields wide, ["Ifma", "Ifma128", "Avx2", "Mulx"]), (a64Fields wide, if wide == 0 then ["Neon", "Words", "Sve"] else ["Neon", "Sve"])].findSome? fun (l, names) => (names.zip l).lookup f | throwError f
  for k in List.range 8 do for (a, short) in [(0, false), (1, false), (5, false), (2, false), (2, true)] do for blank in [false, true] do
    for (space, v, numbers) in (e.2.2.flatMap (valued wide a e.2.1)).map (fun v => (space, v, [a, branching wide a e.2.1, v, k])) ++ (routed e.1).map fun x => (space ++ `Tuned, x.2, [x.2, a, x.1, x.2, k]) do
      let name := s!"left{a}_{v}_{k}{if short then "_short" else ""}{if blank then "_blank" else ""}"
      let t := (← getConstInfo (space ++ .mkSimple name)).type.getForallBody
      let some src := (t.getAppArgs[0]?.bind (·.constName?)).bind fun p => (env.find? (p ++ `source)).bind (·.value?) | throwError "{name}"
      unless t.isAppOf ``ForgetsAny && src.isAppOf (space ++ `anyLeft) && src.getAppArgs.toList.filterMap (·.nat?) == numbers && src.appFn!.appArg! == toExpr short && src.appArg! == toExpr blank &&
        t.getAppArgs[2]!.isAppOf (space ++ `dump) && (numbers.length == 4 || t.getAppArgs[2]!.appArg!.nat? == some v) && t.getAppArgs[3]!.nat? == some a && t.getAppArgs[4]! == toExpr short do throwError "{name}"
      let at' := Syntax.mkNatLit (if blank then 9000 else k)
      Command.liftTermElabM do Meta.forallTelescope (← getConstInfo (space ++ .mkSimple name)).type fun xs b => do
        let #[r, x, y, g, j, c, o, l] ← xs.filterM fun x => return !(← Meta.inferType x).isConstOf ``Routines | throwError "{name}"
        let (o, l, d) := (← Meta.inferType o, ← Meta.inferType l, b.getAppArgs[2]!)
        unless o.isAppOf ``Obeys && (numbers.length == 4 || o.getAppArgs[0]!.isFVar) && o.getAppArgs[1:].toArray == #[y, mkConst (if wide == 0 then ``P384 else ``P521), d, r, x, g] && l == mkAppN (mkConst ``Leaves) #[y, d, j, c] && b.getAppArgs[1]! == y &&
          (← Meta.isDefEq b.appArg! (← Term.elabTermAndSynthesize (← `(fun j : ℕ => $at' ≤ j && j < $at' + memoryWords)) none)) do throwError "{name}"

end NistP.Small.Text
