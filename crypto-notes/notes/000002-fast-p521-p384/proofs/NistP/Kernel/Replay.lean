import NistP.Kernel.All
import NistP.Models.Link.Kernel
/-! # Checks of steps against points by recorded commands (imported by the modules in which `Job.passes` stands for `Job.accepts`) -/
namespace NistP.Kernel
open Isa.Kernel
open Lean Meta

initialize replaying : IO.Ref (NameMap Bool) ← IO.mkRef {}

/-- The definition calls the checker of recorded commands, which stands for the one that searches. -/
partial def callsReplay (c : Name) : MetaM Bool := do
  if c == ``Link.Job.passes || c == ``Link.Spec.passes then return true
  if let some b := (← replaying.get).find? c then return b
  replaying.modify (·.insert c false)
  let some (.defnInfo d) := (← getEnv).find? c | return false
  unless (`NistP).isPrefixOf (privateToUserName c) && (← forallTelescopeReducing d.type fun _ r => return r.isConstOf ``Bool) do return false
  let b ← d.value.getUsedConstants.anyM callsReplay
  replaying.modify (·.insert c b)
  return b

partial def allCases (prove : Lean.Expr → M Lean.Expr) (p : Lean.Expr) : M Lean.Expr := do
  if let .forallE n (.const ``Bool _) q _ := p then
    let hs ← [``false, ``true].mapM fun c => allCases prove (q.instantiate1 (mkConst c))
    return mkApp3 (mkConst ``forall_bool) (.lam n (mkConst ``Bool) q .default) hs[0]! hs[1]!
  let some (_, b, _) := p.eq? | throwError "cannot take apart{indentExpr p}"
  prove b

/-- A proof of `e = true`, where `e` has such calls among its parts. -/
unsafe def proveReplay (e : Lean.Expr) : M Lean.Expr := do
  let tt := mkConst ``true
  let goal := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e tt
  let as (b : Lean.Expr) : M Lean.Expr := do mkExpectedTypeHint (← proveReplay b) goal
  let e' := e.consumeMData.headBeta
  if let .letE _ _ v b _ := e' then return ← as (b.instantiate1 v)
  if e' != e then return ← as e'
  unless ← e.getUsedConstants.anyM (callsReplay ·) do
    let g ← mkFreshExprMVar goal
    kernelDecide g.mvarId!
    return ← instantiateMVars g
  let first (i : Nat) : M Lean.Expr := do
    let args := e.getAppArgs
    let g ← mkFreshExprMVar goal
    firstArg (fun h => do
        let some (_, l, _) := (← instantiateMVars (← h.getType)).eq? | throwError "not an equation"
        if l == args[i]! then kernelDecide h else h.assign (← proveReplay l))
      g.mvarId! (mkConst ``Bool) tt args[i]! (.lam `x (← inferType args[i]!) (mkAppN e.getAppFn (args.set! i (.bvar 0))) .default)
    instantiateMVars g
  match e.getAppFnArgs with
  | (``Decidable.decide, #[p, inst]) =>
    if p.isForall then return mkApp3 (mkConst ``decide_eq_true) p inst (← allCases proveReplay p)
    let some (_, b, _) := p.eq? | throwError "cannot take apart{indentExpr e}"
    return mkApp3 (mkConst ``decide_bool) b tt (← proveReplay b)
  | (``and, #[a, b]) => return mkApp4 (mkConst ``and_rule) a b (← proveReplay a) (← proveReplay b)
  | (``List.all, #[α, l, p]) =>
    unless ← isValue l do return ← first 1
    match (← whnfD l).getAppFnArgs with
    | (``List.cons, #[_, a, r]) =>
      mkExpectedTypeHint (mkAppN (mkConst ``Link.all_cons) #[α, p, a, r, ← proveReplay (mkApp p a), ← proveReplay (mkApp3 e.getAppFn α r p)]) goal
    | _ => mkExpectedTypeHint (← mkEqRefl tt) goal
  | (f, args) =>
    if f == ``Link.Job.passes || f == ``Link.Spec.passes then
      -- the values that this process has written out are known to the prover of `Link`
      let known := (← (← readThe (IO.Ref Store)).get).values
      return ← Link.Write.M.run do
        for c in e.getUsedConstants do
          if let some o := known.find? c then
            if (`_kernel).isPrefixOf c then (← read).modify fun s => { s with values := s.values.insert c o }
        withOptions (fun o => o.setBool `link.progress (o.getBool `kernel.progress)) (Link.prove e)
    let info ← getMatcherInfo? f
    let some places := if f == ``cond then some #[1] else info.map fun m => (Array.range m.numDiscrs).map (m.numParams + 1 + ·)
      | let some b ← withTransparency .all (unfoldDefinition? e) | throwError "cannot take apart{indentExpr e}"
        as b
    for i in places do
      unless ← isValue args[i]! do return ← first i
    let args ← args.mapIdxM fun i a => if places.contains i then whnfD a else pure a
    if f == ``cond then return ← as (if args[1]!.isConstOf ``true then args[2]! else args[3]!)
    match ← withTransparency .all (reduceMatcher? (mkAppN e.getAppFn args)) with
    | .reduced b => as b
    | _ => throwError "cannot take apart{indentExpr e}"

/-- Statements with such calls; a plan leaves them case by case. -/
unsafe def replayed (t : Lean.Expr) : M (Option Lean.Expr) := do
  unless ← t.getUsedConstants.anyM (callsReplay ·) do return none
  let some (_, e, _) := t.eq? | throwError "not an equation"
  if let some (whole, leave) ← planning.get then
    let (``Decidable.decide, #[p@(.forallE ..), inst]) := e.getAppFnArgs | return some (← leave t whole)
    return mkApp3 (mkConst ``decide_eq_true) p inst (← allCases (fun b => do leave (← mkEq b (mkConst ``true)) whole) p)
  some <$> proveReplay e

initialize wholes.modify (·.push (unsafe replayed))

end NistP.Kernel
