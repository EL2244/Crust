import NistP.Small.Whole.Cases
import NistP.Small.Clang.Any
/-! # The check that no case is missing for init, keys, peers and wrong stamps -/
namespace NistP.Small.Clang
open Lean Elab Text

/-- The members of a list of tuples, as numbers -/
partial def rows (l : Lean.Expr) : List (List ℕ) := (l.listLit?.map (·.2)).getD [] |>.map row
where row (e : Lean.Expr) : List ℕ := if e.isAppOfArity ``Prod.mk 4 then row e.appFn!.appArg! ++ row e.appArg! else [e.nat?.getD (if e.isConstOf ``true then 1 else if e.isConstOf ``false then 0 else 2 ^ 64)]

/-- `all_writers F wide`: for each value of cpu that `others_cover` lists and each place, the theorem on field F is there, without premises, on the text with these numbers.
For init and for CHOICE the values are those of `cases_cover` and of `routed_cover`; init has one place for each of the latter. -/
elab "all_writers " f:str wide:num : command => do
  let (env, f, wide) := (← getEnv, f.getString, wide.getNat)
  let cap := Name.mkSimple (f ++ if wide == 0 then "384" else "521")
  let source (p : Lean.Expr) := p.constName?.bind fun p => (env.find? (p ++ `source)).bind (·.value?)
  let there (name head text : Name) (at' : ℕ) (numbers : List ℕ) (wrong : Option Bool) : Command.CommandElabM Unit := do
    let t := (← getConstInfo name).type
    let t := if t.isForall && t.bindingName! == `dg then t.bindingBody! else t
    let some src := t.getAppArgs[at']?.bind source | throwError "{name}"
    unless t.isAppOf head && src.isAppOf text && src.getAppArgs.toList.filterMap (·.nat?) == numbers && wrong.all (src.getAppArgs[4]! == toExpr ·) &&
      (head != `NistP.Small.Prep.Prepares || t.appArg!.nat? == numbers[1]?) do throwError "{name}"
  let listed (name head text : Name) (args : List ℕ := []) : Command.CommandElabM (List (List ℕ)) := do      -- ∀ c ∈ l, head (the text at c) ..
    let .forallE _ _ (.forallE _ m b _) _ := (← getConstInfo name).type | throwError "{name}"
    let some src := (b.getAppArgs[0]!.find? fun x => (source x).isSome).bind source | throwError "{name}"
    unless b.isAppOf head && src.isAppOfArity ``List.map 4 && src.appArg! == m.appFn!.appArg! &&
      (src.find? fun x => x.isAppOf text && x.getAppArgs.toList.filterMap (·.nat?) == args && x.getAppNumArgs > 0).isSome do throwError "{name}"
    return rows src.appArg!
  let some (l, e) := [(x86Fields wide, ["Ifma", "Ifma128", "Avx2", "Mulx"]), (a64Fields wide, if wide == 0 then ["Neon", "Words", "Sve"] else ["Neon", "Sve"])].findSome? fun (l, names) => ((names.zip l).lookup f).map (l, ·) | throwError f
  let (here, init, m) := (`NistP.Small.Clang ++ cap, `NistP.Small.Init ++ cap ++ `Any, e.2.1 % 65536)
  let values := e.2.2
  let need (have' wanted : List (List ℕ)) : Command.CommandElabM Unit := for w in wanted do unless have'.contains w do throwError "{w} is missing"
  let word (v : ℕ) := mkApp (mkConst (`NistP.Small.Text ++ cap ++ `Tuned.head)) (toExpr v)
  for (x, j) in ((e.2.2.flatMap (valued wide 1 e.2.1)).map fun v => ((branching wide 1 e.2.1, v), none)) ++ (routed e.1).zipIdx.map fun (x, j) => (x, some j) do
    for k in j.elim (List.range 8) ([·]) do
      there (init.str s!"init{x.2}_{k}") `NistP.Small.Init.Makes (init ++ `maker) 3 [k, x.1, x.2] none
      let t := (← getConstInfo (init.str s!"init{x.2}_{k}")).type
      let t := if t.isForall then t.bindingBody! else t
      unless (t.getAppArgs[3]?.bind source).map (·.appArg!) == t.getAppArgs[4]? && (if j.isNone then t.getAppArgs[4]!.isAppOf (`NistP.Small.Text ++ cap ++ `head) else t.getAppArgs[4]! == word x.2) do throwError "init{x.2}_{k}"
    need (← listed (here.str s!"wrong_choice{x.2}") ``Refuses (here ++ `choiceRefuser)) ((List.range 4).map fun a => [a, a, x.1, x.2, 0])
    let .forallE _ _ (.forallE _ _ b _) _ := (← getConstInfo (here.str s!"wrong_choice{x.2}")).type | throwError f
    unless if j.isNone then b.getAppArgs[3]!.nat? == some 0 else (b.getAppArgs[3]!.find? (· == word x.2)).isSome do throwError "wrong_choice{x.2}"
  for v in values do
    for k in List.range 8 do
      for (i, x) in [(0, "key"), (3, "peer")] do there (here.str s!"any_{x}_{v}_{k}") `NistP.Small.Prep.Prepares (here ++ `anyWriter) 3 [k, i, m, v] false
    for i in [0, 3] do there (here.str s!"wrong_writer{i}_{v}") ``Refuses (here ++ `anyWriter) 0 [1, i, m, v] true
    need (← listed (here.str s!"wrong_curve{v}") ``Refuses (here ++ `anyRefuser)) ((List.range 6).map fun a => [a, a, m, v, 0])
    need (← listed (here.str s!"wrong_pair{v}") ``Refuses (here ++ `pairRefuser)) ([4, 5].map fun a => [a, a, m, v, 0])
  need (← listed (here ++ `wrong_peer) ``Refuses (here ++ `anyRefuser)) (values.map fun v => [5, 5, m, v, 1])
  for k in List.range 8 do
    need (← listed (here.str s!"wrong_key{k}") ``Refuses (here ++ `anyRefuser)) (values.map fun v => [k, 4, m, v, 1])
  for o in l do if o.1 != e.1 then for x in choosing o do need (← listed (here.str s!"other{x.2}") ``SmallBase.Words.Acts (here ++ `other) [x.1, x.2]) ((List.range 6).map ([·]))

end NistP.Small.Clang
