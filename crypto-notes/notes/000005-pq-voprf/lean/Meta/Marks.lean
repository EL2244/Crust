import Meta.Fwd
import Sylvanite.Proof.Leak.MarkRules
/-!
Untrusted. The tactic `read_marks [f ..]` turns a goal `pubs (g.tr ..) = w` into `v = w`, where `v` is read off the term of the trace.
A call of `m.g` uses the theorem `Said.m_g` if there is one. Calls of api.rs and of the functions `f ..` are left as they are,
and other calls are expanded.
-/
open Lean Meta Elab Tactic Aeneas.Std

namespace Sylvanite.Leak.Marks
open Instrument Check Decl

def isDict (ty : Expr) : Bool := ty.isAppOfArity ``Prod 2 && (isTraceFn ty.appFn!.appArg! || ty.appFn!.appArg!.isAppOf ``Prod)

def plainDict : Name := `Sylvanite.Leak.Plain.traces
/-- The traces of what the caller supplies. -/
def supplied (n : Name) : Bool := (`Sylvanite.Leak).isPrefixOf n && n.getString! == "d"

def silent (t : Expr) : Decl.M Bool := do
  if ← loud t then return false
  if t.getUsedConstants.any fun n => n == plainDict || supplied n then return false
  for x in (collectFVars {} t).fvarIds do
    if isDict (← whnfR (← x.getType)) && !(← read).contains (.fvar x) then return false
  return true

def quiet? (t : Expr) : Decl.M (Option G) := do
  unless ← silent t do return none
  let g ← good t
  return if g.q then some g else none

/-- From a proof of `pubs t = a ++ b`. -/
def cat (t a b h : Expr) : MetaM (Expr × Expr) := do
  if b == nil then return (a, mkApp3 (c ``Mark.last) t a h)
  return (← if a == nil then pure b else mkAppM ``HAppend.hAppend #[a, b], h)

/-- The dictionary under a chain of projections, and the number of the entry. -/
partial def base (d : Expr) (i : Nat := 0) : Expr × Nat :=
  if d.isAppOfArity ``Prod.snd 3 then base d.appArg! (i + 1) else (d, i)

/-- Applies the theorem `s : ∀ .., pubs t = w`. -/
def use (s : Name) (t : Expr) : MetaM (Option (Expr × Expr)) := do
  unless (← getEnv).contains s do return none
  let (xs, _, ty) ← forallMetaTelescope (← inferType (c s))
  unless ← withReducibleAndInstances (isDefEq ty.appFn!.appArg!.appArg! t) do throwError "{s} does not apply to {t}"
  return some (← instantiateMVars ty.appArg!, ← instantiateMVars (mkAppN (c s) xs))

def said (s : String) : Name := .str `Sylvanite.Leak.Said s
def eqP (t v : Expr) : MetaM Expr := mkEq (mkApp (c ``pubs) t) v

/-- Shorter forms that unfold to the same. -/
def short (m w : Expr) : MetaM Expr := do
  let .lam _ _ b _ := w | mkAppM ``given #[m, w]
  if b.isAppOfArity ``Option.elim 5 then
    let a := b.getAppArgs
    if a[2]! == .bvar 0 && a[3]! == nil && !a[4]!.hasLooseBVars then return ← mkAppM ``givenSome #[m, a[4]!]
  if b.isAppOfArity ``whenOk 4 then
    let r := b.appFn!.appArg!; let f := b.appArg!
    if r == .bvar 0 && !f.hasLooseBVars then return ← mkAppM ``givenOk #[m, f]
    if r == .proj ``Prod 0 (.bvar 0) then
      let α := w.bindingDomain!
      let g ← withLocalDeclD `h α.appArg! fun h => do
        withLocalDeclD `p α fun p => do
          let f := (f.instantiate1 p).replace fun e => if e == .proj ``Prod 1 p then some h else none
          if f.containsFVar p.fvarId! then return none
          lambdaBoundedTelescope f 1 fun xs f => return some (← mkLambdaFVars (xs.push h) f)
      if let some g := g then return ← mkAppM ``givenOk₂ #[m, g]
  mkAppM ``given #[m, w]

def body : Expr → Nat → Expr
  | .lam _ _ b _, k + 1 => body b k
  | e, _ => e

partial def binder (u : Expr) : Name :=
  if u.isLambda then u.bindingName!.eraseMacroScopes else `p

partial def norm (keep : Array Name) (t : Expr) : Decl.M (Expr × Expr) := do
  let norm := norm keep
  let t := head t
  if let some g ← quiet? t then return (nil, mkApp3 (c ``Good.quiet) (lit g.n) t g.h)
  if let some v ← mark? t then return (v, pubsRefl v)
  let a := t.getAppArgs
  let under (n : Name) (α : Expr) (f : Expr → Expr) : Decl.M (Expr × Expr) := withLocalDeclD n α fun x => do
    let (w, h) ← norm (f x); return (← mkLambdaFVars #[x] w, ← mkLambdaFVars #[x] h)
  if let .letE _ _ v b _ := t then return ← norm (b.instantiate1 v)
  if t.isAppOf ``Tr.pre then
    let some g ← quiet? a[0]! | throwError "pre {t}"
    let (v, h) ← norm a[1]!
    return (v, mkAppN (c ``Mark.pre) #[a[1]!, a[0]!, v, lit g.n, g.h, h])
  if t.isAppOf ``Tr.arm then let (v, h) ← norm a[1]!; return (v, mkAppN (c ``Mark.arm) #[a[1]!, v, a[0]!, h])
  if t.isAppOf ``Tr.call then let (v, h) ← norm a[0]!; return (v, mkAppN (c ``Mark.call) #[a[0]!, v, h])
  if t.isAppOfArity ``ite 5 then
    let (v, h) ← norm a[3]!; let (v', h') ← norm a[4]!
    if v == nil && v' == nil then return (nil, mkAppN (c ``Mark.iteN) #[a[3]!, a[4]!, a[1]!, a[2]!, h, h'])
    return (mkAppN (mkConst ``ite [1]) #[pubsTy, a[1]!, a[2]!, v, v'], mkAppN (c ``Mark.ite) #[a[3]!, a[4]!, v, a[1]!, a[2]!, v', h, h'])
  if t.isAppOf ``Tr.seq then
    let α := a[0]!; let m := a[2]!; let u := a[3]!
    let (v, h) ← norm a[1]!
    if ← silent u then
      let g ← all u α
      return (v, mkAppN (c ``Mark.seqQ) #[α, a[1]!, v, lit g.n, m, u, h, g.h])
    let val? := if m.isAppOfArity ``lift 2 || m.isAppOfArity ``Result.ok 2 || m.isAppOf ``sylvanite_ct.public64
        || m.isAppOf ``sylvanite_ct.public_bool then some m.appArg!
      else if m.isAppOf ``sylvanite_ct.public_slice then some (c ``Unit.unit) else none
    if let some x := val? then
      let (w, h') ← norm (mkApp u x)
      return ← cat t v w (mkAppN (c ``Mark.seqOk) #[α, a[1]!, v, m, x, ← mkEqRefl m, u, w, h, h'])
    if m.isAppOf ``core.result.Result.Insts.CoreOpsTry.branch then
      let #[T, E, r] := m.getAppArgs | unreachable!
      let res := α.appFn!.appArg!
      let (w, h1) ← under `v T fun x => mkApp u (mkApp3 (c ``core.ops.control_flow.ControlFlow.Continue) res T x)
      let (w', h2) ← under `e E fun x => mkApp u (mkApp3 (c ``core.ops.control_flow.ControlFlow.Break) res T
        (mkApp3 (mkConst ``core.result.Result.Err [0, 0]) res.appFn!.appArg! E x))
      let k ← if w'.bindingBody! == nil then mkAppM ``whenOk #[r, w] else mkAppM ``either #[r, w, w']
      let h := mkAppN (c ``Mark.seqTry) #[T, E, a[1]!, v, r, u, w, w', h, h1, h2]
      if w.bindingBody! == nil && w'.bindingBody! == nil then return (v, mkAppN (c ``Mark.tryN) #[T, E, t, v, r, h])
      return ← cat t v k h
    let (w, h') ← under (binder u) α (mkApp u)
    if w.bindingBody! == nil then return (v, mkAppN (c ``Mark.seqN) #[α, a[1]!, v, m, u, h, h'])
    return ← cat t v (← short m w) (mkAppN (c ``Mark.seq) #[α, a[1]!, v, m, u, w, h, h'])
  if t.isAppOf ``Tr.loop then
    let (w, h) ← under `s a[0]! (mkApp a[3]!)
    if w.bindingBody! == nil then return (nil, mkAppN (c ``Mark.loopN) #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, h])
    return (← mkAppM ``each #[a[2]!, w, a[4]!], mkAppN (c ``Mark.loop) #[a[0]!, a[1]!, a[2]!, a[3]!, w, a[4]!, h])
  if let some m ← matchMatcherApp? t then
    if m.discrs.size == 1 then
      if m.alts.size == 1 then return ← norm (← reduce t (← eta m.discrs[0]!))
      if (← ctor? m.discrs[0]!).isSome then return ← norm (← reduce t m.discrs[0]!)
    let rs ← (m.alts.zip m.altNumParams).mapM fun (x, k) => lambdaBoundedTelescope x k fun xs b => do
      let (d, h) ← norm b
      return (← mkLambdaFVars xs d, ← mkLambdaFVars xs h)
    if (rs.zip m.altNumParams).all fun (r, k) => body r.1 k == nil then
      return (nil, ← withMotive m 0 (rs.map (·.2)) fun xs => do eqP { m with discrs := xs }.toExpr nil)
    if m.discrs.size == 1 && m.alts.size == 2 && (← simpleMatch m) then
      let ty ← whnfR (← inferType m.discrs[0]!)
      let form? : Option (Expr → MetaM Expr) :=
        if ty.isAppOf ``Option then some fun o => mkAppM ``Option.elim #[o, rs[0]!.1.beta #[c ``Unit.unit], rs[1]!.1]
        else if !ty.isAppOf ``core.result.Result then none
        else if body rs[1]!.1 1 == nil then some fun r => mkAppM ``whenOk #[r, rs[0]!.1]
        else some fun r => mkAppM ``either #[r, rs[0]!.1, rs[1]!.1]
      if let some form := form? then
        return (← form m.discrs[0]!, ← withMotive m 0 (rs.map (·.2)) fun xs => do eqP { m with discrs := xs }.toExpr (← form xs[0]!))
    let md (ds : Array Expr) := withMotive { m with discrs := ds } 1 (rs.map (·.1)) fun _ => pure pubsTy
    return (← md m.discrs, ← withMotive m 0 (rs.map (·.2)) fun xs => do eqP { m with discrs := xs }.toExpr (← md xs))
  let v := mkApp (c ``pubs) t
  if t.isAppOf ``Prod.fst then
    let (d, i) := base a[2]!
    if d.isConstOf plainDict then
      let d' ← unfoldDefinition (← unfoldDefinition d)
      return ← norm (mkAppN (a[2]!.replace (fun e => if e == d then some d' else none) |> mkApp3 t.getAppFn a[0]! a[1]!) a[3:])
    if let .const p _ := d.getAppFn then
      if let some r ← use (said s!"{p.getPrefix.getString!}_{i}") t then return r
    return (v, pubsRefl v)
  let .const f _ := t.getAppFn | throwError "marks: {t}"
  let g := plainName f
  if let some r ← use (said ("_".intercalate (g.components.tail.map toString))) t then return r
  if keep.contains g || (`sylvanite_core.api).isPrefixOf g then return (v, pubsRefl v)
  norm ((← getConstInfo f).value!.beta a)

elab "read_marks " "[" fs:ident* "]" : tactic => withMainContext do
  let keep ← fs.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  let g ← getMainGoal
  let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | throwError "marks: equation"
  let t := l.appArg!
  let env : Std.HashMap Expr (Nat × Expr) := ({} : Std.HashMap _ _).insert (c `Sylvanite.Leak.Of.shake.tr) (8, c `Sylvanite.LeakCode.quiet_shake)
  let (w, h) ← norm keep ((← getConstInfo t.getAppFn.constName!).value!.beta t.getAppArgs) env
  let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq w r)
  g.assign (← mkEqTrans (← mkExpectedTypeHint h (← eqP t w)) m)
  replaceMainGoal [m.mvarId!]

end Sylvanite.Leak.Marks
