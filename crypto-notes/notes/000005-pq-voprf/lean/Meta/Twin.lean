import Meta.Check
import Sylvanite.Proof.Leak.TwinLogic
/-!
Untrusted. `twin_theorems f ..` proves `Sylvanite.Leak.Twin.runs.f`: over the two hash layers of a
`Twin`, the first run of `f` follows the second. `Twin.byHand.g`, if it exists, is used for `g`.
-/
open Lean Meta Elab Command Aeneas.Std sylvanite_core

namespace Sylvanite.Leak.TwinPass
open Instrument Check

structure Ctx where
  p : Expr
  env : Std.HashMap Expr (Expr × Expr) := {}
abbrev S := ReaderT Ctx MetaM

initialize done : IO.Ref (Std.HashMap (Name × Name × Array Expr) Name) ← IO.mkRef {}

def fld (n : Name) : S Expr := return mkApp (mkConst n) (← read).p
def other (e : Expr) : S Expr := do
  let c ← read
  return e.replace fun x =>
    if x.isAppOfArity ``Twin.left 1 then some (mkApp (mkConst ``Twin.right) c.p)
    else if x.isAppOfArity ``Twin.d 1 then some (mkApp (mkConst ``Twin.d') c.p)
    else (c.env[x]?).map (·.1)
def depends (e : Expr) : S Bool := do
  let c ← read
  return e.hasAnyFVar fun v => v == c.p.fvarId! || c.env.contains (.fvar v)

/-- The rule `n` with its binders given by name. -/
def rule (n : Name) (kv : List (Name × Expr)) : S Expr := do
  let kv := (`φ, ← fld ``Twin.φ) :: (`A, ← fld ``Twin.A) :: kv
  let rec go (ty : Expr) (xs : Array Expr) : Array Expr := match ty with
    | .forallE x _ b _ => match kv.lookup x.eraseMacroScopes with
      | some v => go b (xs.push v)
      | none => xs
    | _ => xs
  return mkAppN (mkConst n) (go (← getConstInfo n).type #[])

partial def rel (ty : Expr) : S Expr := do
  unless ← depends ty do return mkApp (mkConst ``Eq [1]) ty
  if ty.isAppOf ``HashState.State then return ← fld ``Twin.RS
  if ty.isAppOf ``HashState.Reader then return ← fld ``Twin.RR
  if ty.isAppOf ``transcript.Transcript then return ← fld ``Twin.RT
  let two (n : Name) : S Expr := do
    let a := ty.appFn!.appArg!; let b := ty.appArg!
    return mkAppN (mkConst n) #[a, ← other a, b, ← other b, ← rel a, ← rel b]
  if ty.isAppOfArity ``Prod 2 then return ← two ``HProd
  if ty.isAppOfArity ``ControlFlow 2 then return ← two ``HCF
  throwError "twin: type {ty}"

partial def related (e : Expr) : S Expr := do
  let e := head e
  let ty ← inferType e
  unless ← depends ty do
    if ← depends e then throwError "twin: {e} depends on the layer"
    return ← mkEqRefl e
  if let some (_, h) := (← read).env[e]? then return h
  if e.isAppOfArity ``Prod.mk 4 then
    let a := e.appFn!.appArg!; let b := e.appArg!
    let st (x : Expr) : S Expr := return mkApp2 (← rel (← inferType x)) x (← other x)
    return mkApp4 (mkConst ``And.intro) (← st a) (← st b) (← related a) (← related b)
  if let .proj ``transcript.Transcript _ x := e then return ← related x
  if [``transcript.Transcript.mk, ``transcript.Transcript.h, ``ControlFlow.cont, ``ControlFlow.done].any e.isAppOf then
    return ← related e.appArg!
  throwError "twin: value {e}"

def four (e t : Expr) : S (List (Name × Expr)) := return [(`m, e), (`t, t), (`m', ← other e), (`t', ← other t)]
def types (α : Expr) (a a' r : Name) : S (List (Name × Expr)) := return [(a, α), (a', ← other α), (r, ← rel α)]
def mkTw (α e t : Expr) : S Expr :=
  return mkAppN (mkConst ``Tw) #[← fld ``Twin.φ, ← fld ``Twin.A, α, ← other α, ← rel α, e, t, ← other e, ← other t]

/-- A proof of ∀ a a', rel ty a a' → P a a' from k, where P is given on the left value. -/
partial def intro (ty : Expr) (P : Expr → S Expr) (k : Expr → S Expr) : S Expr := do
  let bound (f : Expr → Expr → Expr → S Expr) : S Expr := do
    withLocalDeclD `a ty fun a => do withLocalDeclD `a' (← other ty) fun a' => do
      withLocalDeclD `h (mkApp2 (← rel ty) a a') fun h =>
        withReader (fun c => { c with env := c.env.insert a (a', h) }) (f a a' h)
  let motive := bound fun a a' _ => do mkLambdaFVars #[a, a'] (← P a)
  unless ← depends ty do
    let h ← withLocalDeclD `a ty fun a => do mkLambdaFVars #[a] (← k a)
    return ← rule ``Tw.introEq [(`α, ty), (`P, ← motive), (`h, h)]
  if ty.isAppOfArity ``Prod 2 then
    let α := ty.appFn!.appArg!; let β := ty.appArg!
    let mk (a b : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) α β a b
    let h ← intro α
      (fun a => do withLocalDeclD `b β fun b => do withLocalDeclD `b' (← other β) fun b' => do
        withLocalDeclD `h (mkApp2 (← rel β) b b') fun h =>
          withReader (fun c => { c with env := c.env.insert b (b', h) }) do
            mkForallFVars #[b, b', h] (← P (mk a b)))
      fun a => intro β (fun b => P (mk a b)) fun b => k (mk a b)
    return ← rule ``Tw.introProd ((← types α `α `α' `R) ++ (← types β `β `β' `S) ++ [(`P, ← motive), (`h, h)])
  bound fun a a' h => do mkLambdaFVars #[a, a', h] (← k a)

mutual
partial def walk (α e t : Expr) : S Expr := do
  let e := head e; let t := head t
  unless (← depends e) || (← depends t) do return ← rule ``Tw.refl [(`α, α), (`m, e), (`t, t)]
  let a := e.getAppArgs; let ta := t.getAppArgs
  let same (x : Expr) : S Unit := do if ← depends x then throwError "twin: {x} depends on the layer"
  let ty ← types α `α `α' `R
  if t.isAppOf ``Tr.pre then
    same ta[0]!
    return ← rule ``Tw.pre (ty ++ (← four e ta[1]!) ++ [(`p, ta[0]!), (`j, ← walk α e ta[1]!)])
  if t.isAppOf ``Tr.arm then
    return ← rule ``Tw.arm (ty ++ (← four e ta[1]!) ++ [(`i, ta[0]!), (`j, ← walk α e ta[1]!)])
  if t.isAppOf ``Tr.call then
    return ← rule ``Tw.call (ty ++ (← four e ta[0]!) ++ [(`j, ← walk α e ta[0]!)])
  if e.isLet then
    return ← walk α (e.letBody!.instantiate1 e.letValue!) (t.letBody!.instantiate1 t.letValue!)
  if e.isAppOfArity ``Result.ok 2 then
    same t
    return ← rule ``Tw.ok (ty ++ [(`a, a[1]!), (`a', ← other a[1]!), (`t, t), (`h, ← related a[1]!)])
  if e.isAppOfArity ``Result.fail 2 then
    return ← rule ``Tw.fail (ty ++ [(`m, e), (`t, t), (`t', ← other t), (`e, a[1]!)])
  if e.isAppOfArity ``Bind.bind 6 then
    unless t.isAppOfArity ``Tr.seq 4 do throwError "twin: {e} with trace {t}"
    let β := a[2]!
    let rest := (← types α `β `β' `S) ++ (← four a[4]! ta[1]!) ++
      [(`k, a[5]!), (`k', ← other a[5]!), (`u, ta[3]!), (`u', ← other ta[3]!), (`j, ← walk β a[4]! ta[1]!)]
    let go (x : Expr) := walk α (mkApp a[5]! x) (mkApp ta[3]! x)
    if ← depends β then
      let h ← intro β (fun x => mkTw α (mkApp a[5]! x) (mkApp ta[3]! x)) go
      return ← rule ``Tw.bind ((← types β `α `α' `R) ++ rest ++ [(`h, h)])
    let h ← withLocalDeclD `a β fun x => do mkLambdaFVars #[x] (← go x)
    return ← rule ``Tw.bindEq ((`α, β) :: rest ++ [(`h, h)])
  if e.isAppOfArity ``ite 5 then
    same a[1]!
    return ← rule ``Tw.ite (ty ++ [(`c, a[1]!), (`inst, a[2]!), (`a, a[3]!), (`b, a[4]!), (`a', ← other a[3]!),
      (`b', ← other a[4]!), (`ta, ta[3]!), (`tb, ta[4]!), (`ta', ← other ta[3]!), (`tb', ← other ta[4]!),
      (`ja, ← walk α a[3]! ta[3]!), (`jb, ← walk α a[4]! ta[4]!)])
  if e.isAppOfArity ``loop 4 then
    let cf := mkApp2 (mkConst ``ControlFlow [0, 0]) a[0]! a[1]!
    let fs := [(`body, a[2]!), (`body', ← other a[2]!), (`bt, ta[3]!), (`bt', ← other ta[3]!), (`x, a[3]!)]
    let go (x : Expr) := walk cf (mkApp a[2]! x) (mkApp ta[3]! x)
    if ← depends cf then
      let h ← intro a[0]! (fun x => mkTw cf (mkApp a[2]! x) (mkApp ta[3]! x)) go
      return ← rule ``Tw.loop ((← types a[0]! `α `α' `R) ++ (← types a[1]! `β `β' `S) ++ fs ++
        [(`x', ← other a[3]!), (`h, h), (`r, ← related a[3]!)])
    same a[3]!
    let h ← withLocalDeclD `a a[0]! fun x => do mkLambdaFVars #[x] (← go x)
    return ← rule ``Tw.loopEq ([(`α, a[0]!), (`β, a[1]!), (`h, h)] ++ fs)
  if let some m ← matchMatcherApp? e then
    let #[d] := m.discrs | throwError "twin: match on several values"
    let at' (x : Expr) : S Expr := do walk α (← reduce e x) (← reduce t x)
    if ← isConstructorApp d then return ← at' d
    same d
    if m.alts.size == 1 then return ← at' (← eta d)
    let dty ← inferType d
    let c ← read
    let motive ← withLocalDeclD `z dty fun z => do
      mkLambdaFVars #[z] (← mkTw α (← setDiscr e z) (← setDiscr t z))
    return ← cases dty 0 motive d fun _ _ x => at' x c
  if let some (i, f, xs) ← method? e then
    if i.isAppOf ``Twin.left then
      let m := mkApp (mkConst (`Sylvanite.Leak.Twin ++ Name.mkSimple f.getAppFn.constName!.getString!)) (← read).p
      if ← xs[:1].toArray.anyM fun x => do depends (← inferType x) then
        return mkAppN m (#[xs[0]!, ← other xs[0]!] ++ xs[1:] ++ #[← related xs[0]!])
      return mkAppN m xs
    return ← walk α (← resolve i f xs) t
  let .const f _ := e.getAppFn | throwError "twin: {e}"
  unless t.isAppOf (trOf f) do throwError "twin: call {e} with trace {t}"
  let (nm, xs) ← context f ta
  let mut ys := #[(← read).p]
  for x in xs do
    if ← depends (← inferType x) then ys := ys ++ #[x, ← other x, ← related x]
    else same x; ys := ys.push x
  return mkAppN (mkConst nm) ys

/-- The theorem for f at the instances and types among the arguments ts of its trace. -/
partial def context (f : Name) (ts : Array Expr) : S (Name × Array Expr) := do
  let info ← getFunInfo (mkConst (trOf f))
  -- 0: data, 1: fixed, 2: dictionary
  let mut kind := #[]
  for x in ts, p in info.paramInfo do
    let k ← if kind.size > 0 && kind.back! == 1 && !(← methods ts[kind.size - 1]!).isEmpty then pure 2
      else if p.hasFwdDeps || (← inferType x).isSort || !(← methods x).isEmpty then pure 1 else pure 0
    kind := kind.push k
  let pick (p : Nat → Bool) (xs : Array Expr) := (xs.zip kind).filterMap fun (x, k) => if p k then some x else none
  let hand := `Sylvanite.Leak.Twin.byHand ++ f
  if (← getEnv).contains hand then return (hand, pick (· == 0) ts)
  let c ← read
  let key := (← getMainModule, f, (pick (· != 0) ts).map (·.abstract #[c.p]))
  if key.2.2.any (·.hasFVar) then throwError "twin: fixed arguments of {f}"
  if let some nm := (← done.get)[key]? then return (nm, pick (· == 0) ts)
  let ci ← getConstInfo f; let ti ← getConstInfo (trOf f)
  let rec go (ty : Expr) (i : Nat) (xs vs : Array Expr) : S (Expr × Expr) := do
    if i == kind.size then
      let e := mkAppN (mkConst f) (pick (· != 2) xs)
      let α := (← inferType e).appArg!
      let h ← walk α (ci.value!.beta e.getAppArgs) (ti.value!.beta xs)
      let vs := #[c.p] ++ vs
      return (← mkForallFVars vs (← mkTw α e (mkAppN (mkConst (trOf f)) xs)), ← mkLambdaFVars vs h)
    if kind[i]! != 0 then return ← go (ty.bindingBody!.instantiate1 ts[i]!) (i + 1) (xs.push ts[i]!) vs
    let dom := ty.bindingDomain!
    withLocalDeclD ty.bindingName! dom fun x => do
      let next := go (ty.bindingBody!.instantiate1 x) (i + 1) (xs.push x)
      unless ← depends dom do return ← next (vs.push x)
      withLocalDeclD `x' (← other dom) fun x' => do
        withLocalDeclD `h (mkApp2 (← rel dom) x x') fun h =>
          withReader (fun c => { c with env := c.env.insert x (x', h) }) (next (vs ++ #[x, x', h]))
  let (ty, v) ← try withReader (fun c => { c with env := {} }) (go ti.type 0 #[] #[])
    catch ex => throwError "in {f}:\n{ex.toMessageData}"
  let nm := (← getMainModule) ++ `twin ++ Name.mkSimple s!"n{(← done.get).size}"
  addDecl <| .thmDecl { toConstantVal := ⟨nm, [], ty⟩, value := ← instantiateMVars v }
  done.modify (·.insert key nm)
  return (nm, pick (· == 0) ts)
end

def prove (f : Name) : MetaM Unit :=
  withLocalDeclD `p (mkConst ``Twin) fun p => do
    let l := mkApp (mkConst ``Twin.left) p
    forallTelescope (← instantiateForall (← inferType (mkConst f)) #[l]) fun xs r => do
      let e := mkAppN (mkApp (mkConst f) l) xs
      let t := mkAppN (mkApp2 (mkConst (trOf f)) l (mkApp (mkConst ``Twin.d) p)) xs
      let h ← walk r.appArg! e t { p }
      let k ← mkTw r.appArg! e t { p }
      addDecl <| .thmDecl { toConstantVal := ⟨`Sylvanite.Leak.Twin.runs ++ f, [], ← mkForallFVars (#[p] ++ xs) k⟩
                            value := ← mkLambdaFVars (#[p] ++ xs) h }

elab "twin_theorems " fs:ident* : command => liftTermElabM do
  for f in fs do prove (← realizeGlobalConstNoOverloadWithInfo f)

end Sylvanite.Leak.TwinPass
