import Meta.Instrument
import Sylvanite.Spec.Leak.Sim
import Sylvanite.TCB.Model.Public
/-!
Trusted. `simulate f ..` defines `Of.g.sim` for each translated function `g` that `f` reaches, from
the terms of `g` and of `Of.g.tr`.
-/
open Lean Meta Elab Command Aeneas.Std

namespace Sylvanite.Leak.Simulate
open Instrument

def simOf (f : Name) : Name := `Sylvanite.Leak.Of ++ f ++ `sim
def c (n : Name) : Expr := mkConst n
/-- ∀ xs, Result α becomes ∀ xs, Sim α. -/
def simType (ty : Expr) : MetaM Expr :=
  forallTelescope ty fun xs r => mkForallFVars xs (mkApp (c ``Sim) r.appArg!)

partial def dictType (inst : Expr) : MetaM Expr := do
  tuple ``Prod ``Unit (← (← methods inst).mapM fun f => do
    let ty ← inferType f
    if ← returnsResult ty then simType ty else dictType f)

def arith : List Name := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HNeg.hNeg, ``HDiv.hDiv, ``HMod.hMod,
  ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight, ``massert]

/-- The variable behind a declassified slice, and its new value if the slice becomes v. -/
def rebind (s v : Expr) : MetaM (Expr × Expr) := do
  if s.isFVar then return (s, v)
  unless s.appArg!.isFVar do throwError "declassify a local variable, not {s}"
  if s.isAppOf ``alloc.vec.Vec.deref then return (s.appArg!, ← mkAppM ``alloc.vec.Vec.mk #[v])
  if s.isAppOf ``Aeneas.Std.Array.to_slice then return (s.appArg!, ← mkAppM ``Aeneas.Std.Array.from_slice #[s.appArg!, v])
  throwError "declassify a local variable, not {s}"

mutual
/-- The dictionary of simulators for inst; d is that of traces. The reader maps parameters to theirs. -/
partial def dict (inst d : Expr) : M Expr := do
  if let some s ← known inst then return s
  tuple ``Prod.mk ``Unit.unit (← (← methods inst).mapM fun f => do
    let ty ← inferType f; let t ← entry d inst f
    if ← returnsResult ty then
      forallTelescope ty fun xs _ => do mkLambdaFVars xs (← sim (mkAppN f xs) (← whnfR (mkAppN t xs)))
    else dict f t)

partial def simFun (k u : Expr) : M Expr := do
  if k.isAppOfArity ``uncurry 4 then
    let #[α, β, γ, f] := k.getAppArgs | unreachable!
    return mkAppN k.getAppFn #[α, β, ← simType γ, ← simFun f u.appArg!]
  lambdaBoundedTelescope k 1 fun xs b => do
    let t := u.beta xs
    mkLambdaFVars xs (← if (← inferType b).isForall then simFun b t else sim b t)

/-- The simulator of the term e with trace t. -/
partial def sim (e t : Expr) : M Expr := do
  let e := e.consumeMData
  let α := (← inferType e).appArg!
  let a := e.getAppArgs; let ta := t.getAppArgs
  if t.isAppOf ``Tr.pre then return mkApp3 (c ``Sim.pre) α ta[0]! (← sim e ta[1]!)
  if t.isAppOf ``Tr.arm then return mkApp3 (c ``Sim.arm) α ta[0]! (← sim e ta[1]!)
  if t.isAppOf ``Tr.call then return mkApp2 (c ``Sim.call) α (← sim e ta[0]!)
  if let .letE x ty v b _ := e then
    if v.isAppOf ``alloc.vec.Vec.deref then return ← sim (b.instantiate1 v) (t.letBody!.instantiate1 v)
    return ← withLetDecl x ty v fun x => do
      mkLetFVars #[x] (← sim (b.instantiate1 x) (t.letBody!.instantiate1 x)) (usedLetOnly := false)
  if e.isAppOfArity ``Bind.bind 6 then
    let m := a[4]!
    let bind (β s k : Expr) := mkAppN (c ``Sim.bind) #[β, α, s, k]
    if m.isAppOf ``sylvanite_ct.public_slice then
      let ty ← inferType m.appArg!
      return ← withLocalDeclD `v ty fun v => do
        let (x, new) ← rebind m.appArg! v
        let rest ← sim (a[5]!.beta #[c ``Unit.unit]) (ta[3]!.beta #[c ``Unit.unit])
        return bind ty (mkApp (c ``Sim.public_slice) (← headType ty.appArg!).appArg!)
          (← mkLambdaFVars #[v] (rest.replaceFVar x new))
    if m.isAppOfArity ``lift 2 && m.appArg!.isAppOf ``Aeneas.Std.Array.to_slice then
      let rest ← sim (a[5]!.beta #[m.appArg!]) (ta[3]!.beta #[m.appArg!])
      return bind a[2]! (← sim m ta[1]!) (mkLambda `_ .default a[2]! rest)
    return bind a[2]! (← sim m ta[1]!) (← simFun a[5]! ta[3]!)
  if e.isAppOfArity ``ite 5 then
    return mkAppN (mkConst ``ite [1]) #[mkApp (c ``Sim) α, a[1]!, a[2]!, ← sim a[3]! ta[3]!, ← sim a[4]! ta[4]!]
  if e.isAppOf ``uncurry then
    return mkAppN (← simFun (mkAppN e.getAppFn a[:4]) (mkAppN t.getAppFn ta[:4])) a[4:]
  if e.isAppOfArity ``loop 4 then return mkAppN (c ``Sim.loop) #[a[0]!, a[1]!, ← simFun a[2]! ta[3]!, a[3]!]
  if let (some m, some mt) := (← matchMatcherApp? e, ← matchMatcherApp? t) then
    let motive ← lambdaTelescope m.motive fun xs _ => mkLambdaFVars xs (mkApp (c ``Sim) α)
    let alts ← (m.alts.zip (mt.alts.zip m.altNumParams)).mapM fun (x, y, n) =>
      lambdaBoundedTelescope x n fun xs b => do mkLambdaFVars xs (← sim b (y.beta xs))
    return { mt with motive, alts }.toExpr
  if e.isAppOf ``sylvanite_ct.public64 then return c ``Sim.public64
  if e.isAppOf ``sylvanite_ct.public_bool then return c ``Sim.public_bool
  if e.isAppOf ``sylvanite_ct.public_slice then throwError "refused: {e}"
  if arith.any e.isAppOf then
    return mkAppN (c ``Sim.arith) #[α, ← synthInstance (mkApp (mkConst ``Inhabited [1]) α), e, t]
  let .const f _ := e.getAppFn | throwError "refused: {e}"
  unless ← translated f do
    if let some (inst, g, xs) ← method? e then
      unless (← getEnv).contains (primOf f) || (← isFree e) do
        if let some d ← known inst then return mkAppN (← entry d inst g) xs
        return ← sim (← resolve inst g xs) t
    return mkApp3 (c ``Sim.prim) α e t
  if let some (inst, g, xs) ← method? e then
    if let some d ← known inst then return mkAppN (← entry d inst g) xs
    return ← sim (← resolve inst g xs) t
  define f
  let mut r := c (simOf f)
  let mut i := 0
  for x in a do
    r := mkApp r x; i := i + 1
    unless (← methods x).isEmpty do
      r := mkApp2 r ta[i]! (← dict x ta[i]!); i := i + 1
  return r

partial def valueOf (f : Name) : MetaM Expr := do
  let d ← getConstInfo f
  let rec go (xs : List Expr) (ys ts : Array Expr) (body : Expr) : M Expr := do
    let x :: xs := xs | do
      let t := (← getConstInfo (trOf f)).value!.beta ts
      mkLambdaFVars ys (← if ← returnsResult d.type then sim body t else dict body t)
    if (← methods x).isEmpty then return ← go xs (ys.push x) (ts.push x) body
    withLocalDeclD `dict (← Instrument.dictType x) fun dt => do
      withLocalDeclD `sims (← dictType x) fun ds =>
        withReader (·.insert x ds) (go xs (ys ++ #[x, dt, ds]) (ts ++ #[x, dt]) body)
  let value ← withLCtx {} {} <| forallTelescope d.type fun xs _ =>
    try go xs.toList #[] #[] (d.value!.beta xs) {} catch ex => throwError "in {f}: {ex.toMessageData}"
  instantiateMVars value

partial def define (f : Name) : MetaM Unit := do
  if (← getEnv).contains (simOf f) then return
  Instrument.define f
  let value ← valueOf f
  addDecl <| .defnDecl <| mkDefinitionValEx (simOf f) [] (← inferType value) value
    (.regular (getMaxHeight (← getEnv) value + 1)) .safe [simOf f]
end

elab "simulate " fs:ident* : command => liftTermElabM do
  for f in fs do define (← realizeGlobalConstNoOverloadWithInfo f)

/-- `simulate_given g in f ..` defines `Of.f.given s`: `Of.f.sim` with `s` for each call of `g`, also
inside the functions listed before `f`. -/
elab "simulate_given " g:ident " in " fs:ident* : command => liftTermElabM do
  let g ← realizeGlobalConstNoOverloadWithInfo g
  let fs ← fs.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  let given (f : Name) := (simOf f).getPrefix ++ `given
  withLocalDeclD `s (← getConstInfo (simOf g)).type.getForallBody fun s => do
    for f in fs do
      let v := (← getConstInfo (simOf f)).value!.replace fun e =>
        if e.isAppOf (simOf g) then some s
        else (fs.find? fun f => e.isConstOf (simOf f)).map fun f => mkApp (c (given f)) s
      let v ← mkLambdaFVars #[s] v
      addDecl <| .defnDecl <| mkDefinitionValEx (given f) [] (← inferType v) v
        (.regular (getMaxHeight (← getEnv) v + 1)) .safe [given f]

end Sylvanite.Leak.Simulate
