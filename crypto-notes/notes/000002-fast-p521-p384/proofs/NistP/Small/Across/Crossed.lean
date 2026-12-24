import NistP.Small.Whole.Cases
import NistP.Small.Across.Names
import NistP.Small.Across.QuietMachine
/-! # The check that no case of Across/Routed is missing -/
namespace NistP.Small.Across
open Lean Elab

/-- The types of the binders -/
def binders : Lean.Expr → List (BinderInfo × Lean.Expr)
  | .forallE _ t b i => (i, t) :: binders b
  | _ => []

/-- `all_crossed F`: each case of `routed_cover` on field F has a value u of cpu with theorems on the six functions and on what those on secrets leave, over the dump of u,
with no premises but on the machine and its calls. -/
elab "all_crossed " f:str : command => do
  let some n := ["Mulx384", "Mulx521", "Ifma384", "Ifma521", "Avx2384", "Avx2521", "Neon384", "Neon521", "Sve384", "Sve521", "Words384"].idxOf? f.getString | throwError "field"
  let space := `NistP.Small.Across ++ .mkSimple f.getString ++ `Tuned
  let us := (← getEnv).constants.fold (fun l c _ => if c.getPrefix.getPrefix == space && c.getString!.startsWith "function0_" then (c.getString!.drop 10).toNat! :: l else l) []
  for x in Text.routed (n + 2) do
    let some u := us.find? (· &&& x.1 == x.2) | throwError "{x}"
    let (dump, whole) := (mkApp (mkConst (space ++ `dump)) (toExpr u), space ++ .mkSimple s!"Whole{u}")
    for (nm, a) in (List.range 6).map ("function", ·) ++ [0, 1, 2, 5].flatMap fun a => [("forgets", a), ("clears", a)] do
      let s := (← getConstInfo (whole ++ .mkSimple s!"{nm}{a}_{u}")).type
      let t := s.getForallBody
      let states := if nm == "function" then t.isAppOfArity ``AnswersFrom 7 && t.getArg! 2 == dump && (t.getArg! 5).nat? == some a
        else t.isAppOf ``ForgetsFrom && (t.getArg! 2).isAppOf ``Text.entry && (t.getArg! 2).getArg! 0 == dump && ((t.getArg! 2).getArg! 1).nat? == some a
      let (given, others) := (binders s).partition (·.1.isExplicit)
      let fair (c : Name) := c == ``Isa.Core.Loaded || c == ``Blind && nm == "clears" || c.getPrefix == whole && c.getString!.startsWith "Calls"
      unless states && others.length == 4 && given.all (·.2.getAppFn.constName?.any fair) do throwError "{nm}{a}_{u}"

end NistP.Small.Across
