import Meta.Decl
import Sylvanite.Spec.Lemmas.Traced.HideRules
/-!
Untrusted. `hide_theorems f ..` proves `Of.g.hide` for every g that f reaches: hiding the trace of g
under one set of dictionaries gives its trace under the hidden dictionaries.
-/
open Lean Meta Elab Command Aeneas.Std

namespace Sylvanite.Leak.Hide
open Instrument Check Decl

def mkHd (t u : Expr) : Expr := mkApp2 (c ``Hd) t u
def hideOf (f : Name) : Name := `Sylvanite.Leak.Of ++ f ++ `hide

partial def related (ty d e : Expr) : MetaM Expr := do
  if isTraceFn ty then return ← forallTelescope ty fun xs _ => mkForallFVars xs (mkHd (mkAppN d xs) (mkAppN e xs))
  if ty.isAppOfArity ``Prod 2 then
    return mkAnd (← related ty.appFn!.appArg! (fst ty d) (fst ty e)) (← related ty.appArg! (snd ty d) (snd ty e))
  return c ``True

abbrev N := ReaderT (Std.HashMap Expr Expr) MetaM

partial def given (d e : Expr) : N (Option Expr) := do
  if let some r := (← read)[d]? then return r
  unless d.isAppOfArity ``Prod.fst 3 || d.isAppOfArity ``Prod.snd 3 do return none
  let some h ← given d.appArg! e.appArg! | return none
  let ty ← inferType d.appArg!
  let a ← related ty.appFn!.appArg! (fst ty d.appArg!) (fst ty e.appArg!)
  let b ← related ty.appArg! (snd ty d.appArg!) (snd ty e.appArg!)
  return mkApp3 (c (if d.isAppOf ``Prod.fst then ``And.left else ``And.right)) a b h

mutual
partial def every (α f g : Expr) : N Expr :=
  withLocalDeclD `a α fun a => do mkLambdaFVars #[a] (← walk (mkApp f a) (mkApp g a))

partial def walk (t u : Expr) : N Expr := do
  let t := head t; let u := head u
  let a := t.getAppArgs; let b := u.getAppArgs
  if t.isLet then return ← walk (t.letBody!.instantiate1 t.letValue!) (u.letBody!.instantiate1 u.letValue!)
  if t.isAppOf ``List.nil then return c ``Hd.nil
  if t.isAppOfArity ``List.cons 3 then
    return mkAppN (c ``Hd.cons) #[a[2]!, b[2]!, a[1]!, ← mkEqRefl a[1]!, ← walk a[2]! b[2]!]
  if t.isAppOf ``Prim.ops then return mkApp (c ``Hd.ops) a[0]!
  if t.isAppOfArity ``List.flatMap 4 then
    return mkAppN (c ``Hd.flatMap) #[a[0]!, a[2]!, b[2]!, a[3]!, ← every a[0]! a[2]! b[2]!]
  if t.isAppOfArity ``HAppend.hAppend 6 then
    return mkAppN (c ``Hd.append) #[a[4]!, b[4]!, a[5]!, b[5]!, ← walk a[4]! b[4]!, ← walk a[5]! b[5]!]
  if t.isAppOf ``Tr.pre then
    return mkAppN (c ``Hd.pre) #[a[0]!, b[0]!, a[1]!, b[1]!, ← walk a[0]! b[0]!, ← walk a[1]! b[1]!]
  if t.isAppOfArity ``ite 5 then
    return mkAppN (c ``Hd.ite) #[a[3]!, b[3]!, a[4]!, b[4]!, a[1]!, a[2]!, ← walk a[3]! b[3]!, ← walk a[4]! b[4]!]
  if t.isAppOf ``Tr.arm then return mkAppN (c ``Hd.arm) #[a[1]!, b[1]!, a[0]!, ← walk a[1]! b[1]!]
  if t.isAppOf ``Tr.call then return mkAppN (c ``Hd.call) #[a[0]!, b[0]!, ← walk a[0]! b[0]!]
  if t.isAppOf ``Tr.seq then
    return mkAppN (c ``Hd.seq) #[a[0]!, a[1]!, b[1]!, a[2]!, a[3]!, b[3]!, ← walk a[1]! b[1]!, ← every a[0]! a[3]! b[3]!]
  if t.isAppOf ``Tr.loop then
    return mkAppN (c ``Hd.loop) #[a[0]!, a[1]!, a[2]!, a[3]!, b[3]!, a[4]!, ← every a[0]! a[3]! b[3]!]
  if let (some m, some m') := (← matchMatcherApp? t, ← matchMatcherApp? u) then
    let hs ← (m.alts.zip (m'.alts.zip m.altNumParams)).mapM fun (x, y, k) => lambdaBoundedTelescope x k fun xs x => do
      mkLambdaFVars xs (← mkExpectedTypeHint (← walk x (y.beta xs)) (mkHd x (y.beta xs)))
    if ← simpleMatch m then
      return ← withMotive m 0 hs fun xs => pure (mkHd { m with discrs := xs }.toExpr { m' with discrs := xs }.toExpr)
    unless t == u do throwError "hide: match {t}"
    let goal ← mkFreshExprMVar (mkApp (mkLambda `x .default trace (mkHd (.bvar 0) (.bvar 0))) t).headBeta
    for (g, h, k) in (← Split.splitMatch goal.mvarId! t).zip (hs.zip m.altNumParams).toList do
      g.withContext do
        let (xs, _, ty) ← forallMetaBoundedTelescope (← inferType h) k
        unless ← isDefEq ty (← g.getType) do throwError "split {ty} {← g.getType}"
        for x in xs do unless ← x.mvarId!.isAssigned do
          x.mvarId!.assign (← mkAppOptM ``default #[← inferType x, none])
        g.assign (mkAppN h xs)
    return ← instantiateMVars goal
  let .const f _ := t.getAppFn | throwError "hide: {t}"
  if f == ``Prod.fst then
    let some h ← given (mkAppN t.getAppFn a[:3]) (mkAppN u.getAppFn b[:3]) | throwError "dictionary {t}"
    return mkAppN h a[3:]
  if (`Sylvanite.Leak.Prim).isPrefixOf f then return ← walk (← unfoldDefinition t) (← unfoldDefinition u)
  unless (`Sylvanite.Leak.Of).isPrefixOf f do throwError "hide: {t}"
  let f := plainName f
  prove f
  let pos ← dictPos f
  return mkAppN (c (hideOf f)) (a ++ pos.map (b[·]!) ++ (← pos.mapM fun i => do parts (← inferType a[i]!) a[i]! b[i]!))

partial def parts (ty d e : Expr) : N Expr := do
  if let some h ← given d e then return h
  if isTraceFn ty then
    return ← forallTelescope ty fun xs _ => do mkLambdaFVars xs (← walk (mkAppN d xs) (mkAppN e xs))
  if ty.isAppOfArity ``Prod 2 then
    let A := ty.appFn!.appArg!; let B := ty.appArg!
    return mkApp4 (c ``And.intro) (← related A (fst ty d) (fst ty e)) (← related B (snd ty d) (snd ty e))
      (← parts A (head (fst ty d)) (head (fst ty e))) (← parts B (head (snd ty d)) (head (snd ty e)))
  return c ``True.intro

partial def prove (f : Name) : MetaM Unit := do
  if (← getEnv).contains (hideOf f) then return
  let pos ← dictPos f
  let ti ← getConstInfo (trOf f)
  let (ty, v) ← withLCtx {} {} <| forallTelescope ti.type fun xs _ => do
    withVars (← pos.mapM fun i => inferType xs[i]!) fun es => do
      let ys := (pos.zip es).foldl (fun ys (i, e) => ys.set! i e) xs
      withVars (← (pos.zip es).mapM fun (i, e) => do related (← inferType e) xs[i]! e) fun hs => do
        let env := (pos.zip hs).foldl (fun m (i, h) => m.insert xs[i]! h) {}
        let h ← try walk (ti.value!.beta xs) (ti.value!.beta ys) env
          catch ex => throwError "in {f}:\n{ex.toMessageData}"
        let vs := xs ++ es ++ hs
        return (← mkForallFVars vs (mkHd (mkAppN (c (trOf f)) xs) (mkAppN (c (trOf f)) ys)), ← mkLambdaFVars vs h)
  addDecl <| .thmDecl { toConstantVal := ⟨hideOf f, [], ty⟩, value := ← instantiateMVars v }
end

elab "hide_theorems " fs:ident* : command => liftTermElabM do
  for f in fs do prove (← realizeGlobalConstNoOverloadWithInfo f)

end Sylvanite.Leak.Hide
