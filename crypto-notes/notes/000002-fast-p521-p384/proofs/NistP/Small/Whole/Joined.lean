import NistP.Small.Whole.Mulx384Ends
import NistP.Small.Whole.Mulx521Ends
import NistP.Small.Whole.Ifma384Ends
import NistP.Small.Whole.Ifma521Ends
import NistP.Small.Whole.Avx2384Ends
import NistP.Small.Whole.Avx2521Ends
import NistP.Small.Whole.Neon384Ends
import NistP.Small.Whole.Neon521Ends
import NistP.Small.Whole.Sve384Ends
import NistP.Small.Whole.Sve521Ends
import NistP.Small.Whole.Words384Ends
/-! # The check that each case with TUNED is joined to the assembly -/
namespace NistP.Small.Text
open Lean Elab

/-- For each field and class there is a theorem that has `Loaded` as its one premise and ends in `Ends`, on the entry of the field, the dump of the class and all texts that `all_routed` lists; its values of PACE are those of `paces_cover` or, without routines or on AArch64, `pacesOf`; where routines see bits of PACE, there is one for each value that `paced_*` lists. -/
elab "all_joined" : command => do
  let env ← getEnv
  for ((f, e), n) in [("mulx384", ""), ("mulx521", ""), ("ifma384", ""), ("ifma521", ""), ("avx2384", ""), ("avx2521", ""), ("neon384", "384"), ("neon521", "521"), ("sve384", "384s"), ("sve521", "521s"), ("words384", "384w")].zipIdx 2 do for x in routed n do
    let space := `NistP.Small.Text ++ .mkSimple f.capitalize ++ `Tuned
    let dump := mkApp (mkConst (space ++ `dump)) (toExpr x.2)
    let field := if e == "" then mkApp (mkConst ``X86.field) (toExpr f) else mkConst (`NistP.Small.A64 ++ .mkSimple s!"field{e}")
    let there (s : String) (mask v : ℕ) : Command.CommandElabM Unit := do
      let .forallE _ _ (.forallE _ l t _) _ := (← getConstInfo (`NistP.Small.Text ++ .mkSimple s)).type | throwError s
      let some j := (t.find? (·.isAppOf ``Ends)).map (·.getAppArgs) | throwError s
      let chosen := j[5]! == dump || e != "" && (j[5]!.find? (· == mkApp (mkConst (space ++ `head)) (toExpr x.2))).isSome
      let paced := if j[9]!.isConstOf ``pacesOf then mask == 0 && (e != "" || (env.find? (`NistP.Small.Text ++ .mkSimple s!"plain_{f}_{x.2}")).any fun c => (c.type.find? (· == dump)).isSome) else
        j[9]!.isAppOf ``X86.Routine.pacesAt && j[9]!.getAppArgs.toList.map (·.nat?) == [none, some mask, some v] && j[9]!.getAppArgs[0]! == dump
      unless l.isAppOf ``Isa.Core.Loaded && (e != "" || t.isAppOf ``Ends) && j[2]!.isAppOf (if e == "" then ``sysV else ``A64.aapcs) && j[3]!.appArg! == field && j[8]! == toExpr (f.startsWith "ifma") && chosen && j[6]! == dump && paced do throwError s
      for k in List.range 8 do for a in List.range 6 do for short in if a ∈ [2, 3, 4] then ["", "_short"] else [""] do
        let some c := (← getConstInfo (space ++ .mkSimple s!"any{a}_{x.2}_{k}{short}")).type.find? (·.isAppOf ``AnswersAny) | throwError s
        unless (j[10]!.find? (· == c.getAppArgs[5]!)).isSome do throwError s
    match env.find? (`NistP.Small.Text ++ .mkSimple s!"paced_{f}_{x.2}") with
    | some p =>
      let some (_, l) := (p.type.find? (·.isAppOf ``List.cons)).bind (·.listLit?) | throwError f
      let some mask := (p.type.find? (·.isAppOf ``HAnd.hAnd)).bind (·.appArg!.nat?) | throwError f
      for v in l do there s!"ends_{f}_{x.2}_{v.nat?.get!}" mask v.nat?.get!
    | none => there s!"ends_{f}_{x.2}" 0 0

all_joined

end NistP.Small.Text
