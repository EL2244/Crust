/-
lean --run Print.lean MODULE... -- NAME... (through tools/lk plain): prints the statements of these theorems as Lean elaborated them, with
full names, no field notation and the types of numerals and binders. An application with a telling instance shows all its arguments.
-/
import Lean
open Lean Meta

def options : Options := [`pp.fullNames, `pp.numericTypes, `pp.coercions.types, `pp.funBinderTypes, `pp.letVarTypes, `pp.deepTerms].foldl
  (·.setBool · true) (({} : Options).setBool `pp.fieldNotation false |>.set `pp.maxSteps (10 ^ 9 : Nat))

/-- An instance that the usual notation would hide: a variable, a structure written out, one declared outside Lean and Mathlib,
or one for the types of Lean and Mathlib that is built on such. -/
def telling (a : Expr) : MetaM Bool := do
  let env ← getEnv
  let library (c : Name) := (env.getModuleIdxFor? c).any fun i => [`Init, `Std, `Lean, `Batteries, `Mathlib].contains env.header.moduleNames[i]!.getRoot
  let written (c : Name) := match env.find? c with | some (.ctorInfo k) => isClass env k.induct | _ => false
  let plain (e : Expr) := !e.hasFVar && e.getUsedConstants.all fun c => library c && !written c
  let a ← Core.betaReduce (← zetaReduce (← Core.transform a (post := fun e => return .done e.consumeMData)))
  return !plain a.getLambdaBody.getAppFn || plain (← inferType a) && !plain a

def shown (e : Expr) : MetaM Expr :=
  transform e (post := fun e => do
    unless e.isApp do return .done e
    let info ← getFunInfoNArgs e.getAppFn e.getAppNumArgs
    unless ← (info.paramInfo.zip e.getAppArgs).anyM fun (p, a) => pure p.isInstImplicit <&&> telling a do return .done e
    return .done <| (mkAppN e.getAppFn (e.getAppArgs.map fun a => if a.isAtomic || a.isMData then a else a.setPPExplicit false)).setPPExplicit true)

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let (mods, names) := args.span (· != "--")
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {} (loadExts := true)
  for n in names.tail do
    let print : MetaM Format := do ppExpr (← shown (← getConstInfo n.toName).type)
    let (f, _) ← print.toIO { fileName := "", fileMap := default, options, maxRecDepth := 10 ^ 6, maxHeartbeats := 0 } { env }
    IO.println s!"## {n}\n\n```\n{f.pretty 160}\n```\n"
