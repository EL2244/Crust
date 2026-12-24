import Meta.Check
import Sylvanite.Spec.Lemmas.Traced.DeclRules
/-!
Untrusted. `declass n f ..` proves `good.g : Good q k (tr.g ..)` for every g that f reaches, and for
those that declassify defines `Of.g.dec` and proves `Of.g.dec.sound : D [] (g ..) (tr.g ..) (Of.g.dec ..)`.
The dictionaries of f are assumed quiet and at most n deep. A theorem's name ends in `_d` for each dictionary of depth d.
A call with a dictionary that declassifies is unfolded and has no theorem.
-/
open Lean Meta Elab Command Aeneas.Std

namespace Sylvanite.Leak.Decl
open Instrument Check

def c (n : Name) : Expr := mkConst n
def pubsTy : Expr := c ``Pubs
def natTy : Expr := c ``Nat
def lit (n : Nat) : Expr := mkNatLit n
def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (c ``Bool) (c ``Bool.true)
def mkGood (q : Bool) (n : Nat) (t : Expr) : Expr := mkApp3 (c ``Good) (toExpr q) (lit n) t
def plainName (f : Name) : Name := f.getPrefix.replacePrefix `Sylvanite.Leak.Of .anonymous
def decOf (f : Name) : Name := `Sylvanite.Leak.Of ++ f ++ `dec
def goodOf (f : Name) (ds : List Nat) : Name :=
  ds.foldl (fun n d => n.appendAfter s!"_{d}") (`Sylvanite.Leak.good ++ f)
def soundOf (f : Name) (ds : List Nat) : Name :=
  ds.foldl (fun n d => n.appendAfter s!"_{d}") (decOf f ++ `sound)

structure G where (q : Bool) (n : Nat) (h : Expr)
  deriving Inhabited
def G.to (g : G) (q : Bool) (n : Nat) (t : Expr) : Expr :=
  if g.q == q && g.n == n then g.h
  else mkAppN (c ``Good.mono) #[toExpr g.q, toExpr q, lit g.n, lit n, t, yes, yes, g.h]

/-- Dictionaries in scope, with their depth and the proof of dictOk. -/
abbrev M := ReaderT (Std.HashMap Expr (Nat × Expr)) MetaM

def isTraceFn (ty : Expr) : Bool := ty.getForallBody.isConstOf ``Trace || ty.getForallBody.isAppOf ``List
def fst (ty d : Expr) := mkApp3 (mkConst ``Prod.fst [0, 0]) ty.appFn!.appArg! ty.appArg! d
def snd (ty d : Expr) := mkApp3 (mkConst ``Prod.snd [0, 0]) ty.appFn!.appArg! ty.appArg! d

/-- Every entry of the dictionary d is quiet and at most n deep. -/
partial def dictOk (n : Nat) (ty d : Expr) : MetaM Expr := do
  if isTraceFn ty then return ← forallTelescope ty fun xs _ => mkForallFVars xs (mkGood true n (mkAppN d xs))
  if ty.isAppOfArity ``Prod 2 then
    return mkAnd (← dictOk n ty.appFn!.appArg! (fst ty d)) (← dictOk n ty.appArg! (snd ty d))
  return c ``True

/-- The hypothesis for a part of a dictionary in scope. -/
partial def known (d : Expr) : M (Option (Nat × Expr)) := do
  if let some r := (← read)[d]? then return r
  unless d.isAppOfArity ``Prod.fst 3 || d.isAppOfArity ``Prod.snd 3 do return none
  let some (n, h) ← known d.appArg! | return none
  let ty ← inferType d.appArg!
  let a ← dictOk n ty.appFn!.appArg! (fst ty d.appArg!); let b ← dictOk n ty.appArg! (snd ty d.appArg!)
  return some (n, mkApp3 (c (if d.isAppOf ``Prod.fst then ``And.left else ``And.right)) a b h)

/-- The positions of the dictionaries among the parameters of tr.f. -/
def dictPos (f : Name) : MetaM (Array Nat) := do
  forallTelescope (← getConstInfo (trOf f)).type fun xs _ =>
    (Array.range xs.size).filterM fun i => return (← xs[i]!.fvarId!.getUserName) == `dict

initialize goods : IO.Ref (NameMap (Bool × Nat)) ← IO.mkRef {}

def withMotive (m : MatcherApp) (u : Level) (alts : Array Expr) (k : Array Expr → MetaM Expr) : MetaM Expr := do
  let motive ← lambdaTelescope m.motive fun xs _ => do mkLambdaFVars xs (← k xs)
  return { m with motive, alts, matcherLevels := m.matcherLevels.set! m.uElimPos?.get! u }.toExpr

/-- The alternatives are the constructors, so a match on a pattern reduces. -/
def simpleMatch (m : MatcherApp) : MetaM Bool := do
  if m.alts.size == 1 then return true
  let #[d] := m.discrs | return false
  let .ind _ _ _ cs _ ← shape (← inferType d) | return false
  return cs.size == m.alts.size && (cs.zip m.altNumParams).all fun (c, n) => n == max c.2.size 1

initialize louds : IO.Ref (NameMap Bool) ← IO.mkRef {}
partial def loudName (n : Name) : MetaM Bool := do
  if (`Sylvanite.Leak.Prim.sylvanite_ct).isPrefixOf n then return n.getString!.startsWith "public"
  unless ((`Sylvanite.Leak.Of).isPrefixOf n && n.getString! == "tr") do return false
  if let some b := (← louds.get).find? n then return b
  let b ← (← getConstInfo n).value!.getUsedConstants.anyM loudName
  louds.modify (·.insert n b); return b
def loud (t : Expr) : MetaM Bool := t.getUsedConstants.anyM loudName

/-- A dictionary that is passed to f declassifies; such calls are expanded in place. -/
def loudDict (f : Name) (a : Array Expr) : MetaM Bool := do (← dictPos f).anyM fun i => loud a[i]!

mutual
partial def all (f : Expr) (α : Expr) : M G :=
  withLocalDeclD `a α fun a => do
    let g ← good (mkApp f a)
    return { g with h := ← mkLambdaFVars #[a] g.h }

/-- Weakens a proof of ∀ a, Good (f a). -/
partial def allTo (g : G) (q : Bool) (n : Nat) (f α : Expr) : MetaM Expr :=
  if g.q == q && g.n == n then return g.h else
  withLocalDeclD `a α fun a => mkLambdaFVars #[a] ({ g with h := mkApp g.h a }.to q n (mkApp f a))

partial def good (t : Expr) : M G := do
  let t := head t
  let a := t.getAppArgs
  let two (r : Name) (pre : Array Expr) (x y : Expr) (mid : Array Expr) : M G := do
    let gx ← good x; let gy ← good y
    let q := gx.q && gy.q; let n := max gx.n gy.n
    return ⟨q, n, mkAppN (c r) (pre ++ #[toExpr q, lit n, x, y] ++ mid ++ #[gx.to q n x, gy.to q n y])⟩
  if let .letE x ty v b _ := t then
    return ← withLocalDeclD x ty fun x => do
      let g ← good (b.instantiate1 x)
      return { g with h := mkApp (← mkLambdaFVars #[x] g.h) v }
  if t == oneOp then return ⟨true, 0, mkAppN (c ``Good.cons) #[toExpr true, lit 0, a[2]!, a[1]!, yes, c ``Good.nil]⟩
  if t.isAppOf ``List.nil then return ⟨true, 0, c ``Good.nil⟩
  if t.isAppOfArity ``List.cons 3 then
    if a[1]!.isAppOf ``Ev.pub && a[2]!.isAppOf ``List.nil then return ⟨false, 0, mkApp (c ``Good.pub) a[1]!.appArg!⟩
    let g ← good a[2]!
    return { g with h := mkAppN (c ``Good.cons) #[toExpr g.q, lit g.n, a[2]!, a[1]!, yes, g.h] }
  if t.isAppOf ``Prim.ops then return ⟨true, 0, mkApp (c ``Good.ops) a[0]!⟩
  if t.isAppOfArity ``List.flatMap 4 then
    let g ← all a[2]! a[0]!
    return { g with h := mkAppN (c ``Good.flatMap) #[a[0]!, toExpr g.q, lit g.n, a[2]!, a[3]!, g.h] }
  if t.isAppOfArity ``HAppend.hAppend 6 then return ← two ``Good.append #[] a[4]! a[5]! #[]
  if t.isAppOf ``Tr.pre then return ← two ``Good.pre #[] a[0]! a[1]! #[]
  if t.isAppOfArity ``ite 5 then return ← two ``Good.ite #[] a[3]! a[4]! #[a[1]!, a[2]!]
  if t.isAppOf ``Tr.arm then
    let g ← good a[1]!
    return { g with h := mkAppN (c ``Good.arm) #[toExpr g.q, lit g.n, a[1]!, a[0]!, g.h] }
  if t.isAppOf ``Tr.call then
    let g ← good a[0]!
    return ⟨g.q, g.n + 1, mkAppN (c ``Good.call) #[toExpr g.q, lit g.n, a[0]!, g.h]⟩
  if t.isAppOf ``Tr.seq then
    let gx ← good a[1]!; let gy ← all a[3]! a[0]!
    let q := gx.q && gy.q; let n := max gx.n gy.n
    return ⟨q, n, mkAppN (c ``Good.seq) #[a[0]!, toExpr q, lit n, a[1]!, a[2]!, a[3]!, gx.to q n a[1]!, ← allTo gy q n a[3]! a[0]!]⟩
  if t.isAppOf ``Tr.loop then
    let g ← all a[3]! a[0]!
    return { g with h := mkAppN (c ``Good.loop) #[a[0]!, a[1]!, toExpr g.q, lit g.n, a[2]!, a[3]!, a[4]!, g.h] }
  if let some m ← matchMatcherApp? t then
    let gs ← (m.alts.zip m.altNumParams).mapM fun (alt, k) => lambdaBoundedTelescope alt k fun xs b => do
      let g ← good b
      return { g with h := ← mkLambdaFVars xs g.h }
    let q := gs.all (·.q); let n := gs.foldl (max · ·.n) 0
    let hs ← (gs.zip (m.alts.zip m.altNumParams)).mapM fun (g, alt, k) => lambdaBoundedTelescope alt k fun xs b =>
      mkLambdaFVars xs ({ g with h := mkAppN g.h xs }.to q n b)
    if ← simpleMatch m then
      return ⟨q, n, ← withMotive m 0 hs fun xs => pure (mkGood q n { m with discrs := xs }.toExpr)⟩
    let goal ← mkFreshExprMVar (mkGood q n t)
    for (g, h, k) in (← Split.splitMatch goal.mvarId! t).zip (hs.zip m.altNumParams).toList do
      g.withContext do
        let (xs, _, ty) ← forallMetaBoundedTelescope (← inferType h) k
        unless ← isDefEq ty (← g.getType) do throwError "split {ty} {← g.getType}"
        for x in xs do unless ← x.mvarId!.isAssigned do
          let ty ← instantiateMVars (← inferType x)
          let loc ← (← getLCtx).findDeclM? fun d => do
            if !d.isImplementationDetail && (← isDefEq d.type ty) then return some d.toExpr else return none
          x.mvarId!.assign (← match loc with
            | some e => pure e
            | none => mkAppOptM ``default #[ty, none])
        g.assign (mkAppN h xs)
    return ⟨q, n, ← instantiateMVars goal⟩
  let .const f _ := t.getAppFn | throwError "good: {t}"
  if f == ``Prod.fst then
    let some (n, h) ← known (mkAppN t.getAppFn a[:3]) | throwError "dictionary {t}"
    return ⟨true, n, mkAppN h a[3:]⟩
  if (`Sylvanite.Leak.Prim).isPrefixOf f then return ← good (← unfoldDefinition t)
  unless (`Sylvanite.Leak.Of).isPrefixOf f do throwError "good: {t}"
  if ← loudDict (plainName f) a then return ← good ((← getConstInfo f).value!.beta a)
  let (ds, hs) ← dicts (plainName f) a
  let (q, n) ← goodThm (plainName f) ds
  return ⟨q, n, mkAppN (c (goodOf (plainName f) ds)) (a ++ hs)⟩

/-- The depths of the dictionaries that are passed to f, with the proofs. -/
partial def dicts (f : Name) (a : Array Expr) : M (List Nat × Array Expr) := do
  let rs ← (← dictPos f).mapM fun i => do dictProof (← inferType a[i]!) a[i]! none
  return (rs.toList.map (·.1), rs.map (·.2))

partial def dictProof (ty d : Expr) (n? : Option Nat) : M (Nat × Expr) := do
  if let some (n, h) ← known d then
    if n?.isNone || n? == some n then return (n, h)
  let some n := n? | do
    let (n, _) ← parts ty d 0
    return (n, (← parts ty d n).2)
  parts ty d n

partial def parts (ty d : Expr) (n : Nat) : M (Nat × Expr) := do
  if isTraceFn ty then
    return ← forallTelescope ty fun xs _ => do
      let g ← good (mkAppN d xs)
      unless g.q do throwError "a method declassifies: {d}"
      return (g.n, ← mkLambdaFVars xs (g.to true n (mkAppN d xs)))
  if ty.isAppOfArity ``Prod 2 then
    let A := ty.appFn!.appArg!; let B := ty.appArg!
    let (n1, h1) ← parts A (head (fst ty d)) n; let (n2, h2) ← parts B (head (snd ty d)) n
    return (max n1 n2, mkApp4 (c ``And.intro) (← dictOk n A (fst ty d)) (← dictOk n B (snd ty d)) h1 h2)
  return (0, c ``True.intro)

/-- Opens the parameters of tr.f with hypotheses on its dictionaries. -/
partial def params {α} [Inhabited α] (f : Name) (ds : List Nat) (k : Array Expr → Array Expr → Array Expr → M α) : MetaM α := do
  let pos ← dictPos f
  withLCtx {} {} <| forallTelescope (← getConstInfo (trOf f)).type fun xs _ => do
    let tys ← (pos.zip ds.toArray).mapM fun (i, n) => do dictOk n (← inferType xs[i]!) xs[i]!
    withVars tys fun hs => do
      let env := (pos.zip (ds.toArray.zip hs)).foldl (fun e (i, n, h) => e.insert xs[i]! (n, h)) {}
      let es := (Array.range xs.size).filterMap fun i => if pos.contains i then none else some xs[i]!
      try k xs es hs env catch ex => throwError "in {f}:\n{ex.toMessageData}"

partial def goodThm (f : Name) (ds : List Nat) : MetaM (Bool × Nat) := do
  let nm := goodOf f ds
  if let some r := (← goods.get).find? nm then return r
  if let some ci := (← getEnv).find? nm then
    let a := ci.type.getForallBody.getAppArgs
    return (a[0]!.isConstOf ``Bool.true, a[1]!.nat?.get!)
  let (q, n, ty, v) ← params f ds fun xs _ hs => do
    let g ← good ((← getConstInfo (trOf f)).value!.beta xs)
    return (g.q, g.n, ← mkForallFVars (xs ++ hs) (mkGood g.q g.n (mkAppN (c (trOf f)) xs)), ← mkLambdaFVars (xs ++ hs) g.h)
  addDecl <| .thmDecl { toConstantVal := ⟨nm, [], ty⟩, value := ← instantiateMVars v }
  goods.modify (·.insert nm (q, n))
  return (q, n)
end

def listNat : Expr := mkApp (mkConst ``List [0]) natTy
def nil : Expr := mkApp (mkConst ``List.nil [0]) listNat
def resPubs : Expr := mkApp (mkConst ``Result [0]) pubsTy
def app (acc d : Expr) : MetaM Expr := if acc == nil then pure d else mkAppM ``HAppend.hAppend #[acc, d]
def ok (x : Expr) : Expr := mkApp2 (mkConst ``Result.ok [0]) pubsTy x
def mkD (α acc e t d : Expr) : Expr := mkAppN (c ``D) #[α, acc, e, t, d]
def mkBind (like α m k : Expr) : Expr :=
  mkAppN like.getAppFn #[like.getAppArgs[0]!, like.getAppArgs[1]!, α, pubsTy, m, k]
def bindFn : MetaM Expr := do
  mkAppOptM ``Bind.bind #[mkConst ``Result [0], none]

/-- What a mark declassifies. -/
def mark? (t : Expr) : MetaM (Option Expr) := do
  let .const n _ := t.getAppFn | return none
  unless (`Sylvanite.Leak.Prim.sylvanite_ct).isPrefixOf n && (← loudName n) do return none
  let v := (← unfoldDefinition t).getAppArgs[1]!.appArg!
  return some (mkApp3 (mkConst ``List.cons [0]) listNat v nil)

def pubsRefl (v : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) pubsTy v

mutual
/-- The continuation for dec, and a proof that takes the arguments of k. -/
partial def fn (β acc k u : Expr) : M (Expr × Expr) := do
  if k.isAppOfArity ``uncurry 4 then
    let #[α₁, α₂, γ, f] := k.getAppArgs | unreachable!
    let (d, h) ← fn β acc f u.appArg!
    let p := mkApp2 (mkConst ``Prod [0, 0]) α₁ α₂
    return (mkAppN k.getAppFn #[α₁, α₂, ← forallTelescope γ fun xs _ => mkForallFVars xs resPubs, d],
      ← withLocalDeclD `p p fun x => mkLambdaFVars #[x] (mkApp2 h (.proj ``Prod 0 x) (.proj ``Prod 1 x)))
  lambdaBoundedTelescope k 1 fun xs b => do
    let t := u.beta xs
    let (d, h) ← if (← inferType b).isForall then fn β acc b t else dec β acc b t
    return (← mkLambdaFVars xs d, ← mkLambdaFVars xs h)

partial def dec (α acc e t : Expr) : M (Expr × Expr) := do
  let e := e.consumeMData.headBeta; let t := t.consumeMData.headBeta
  let t := if t.isAppOf ``Prod.fst then head t else t
  let a := e.getAppArgs; let ta := t.getAppArgs
  unless ← loud t do
    let g ← good t
    return (ok acc, mkAppN (c ``D.quiet) #[α, acc, lit g.n, t, e, g.h])
  if let some v ← mark? t then
    return (ok (← app acc v), mkAppN (c ``D.leaf) #[α, acc, v, t, e, pubsRefl v])
  if t.isAppOf ``Tr.pre then
    let g ← good ta[0]!
    let (d, h) ← dec α acc e ta[1]!
    return (d, mkAppN (c ``D.pre) #[α, acc, lit g.n, e, ta[1]!, d, ta[0]!, g.h, h])
  if t.isAppOf ``Tr.arm then
    let (d, h) ← dec α acc e ta[1]!
    return (d, mkAppN (c ``D.arm) #[α, acc, e, ta[1]!, d, ta[0]!, h])
  if t.isAppOf ``Tr.call then
    let (d, h) ← dec α acc e ta[0]!
    return (d, mkAppN (c ``D.call) #[α, acc, e, ta[0]!, d, h])
  if let .letE x ty v b _ := e then
    return ← withLocalDeclD x ty fun y => do
      let (d, h) ← dec α acc (b.instantiate1 y) (t.letBody!.instantiate1 y)
      let d := d.abstract #[y]
      return (if d.hasLooseBVars then .letE x ty v d true else d, mkApp (← mkLambdaFVars #[y] h) v)
  if e.isAppOfArity ``Bind.bind 6 then
    let β := a[2]!; let m := a[4]!; let k := a[5]!; let tm := ta[1]!; let u := ta[3]!
    unless ← loud u do
      let (d, h) ← dec β acc m tm
      let g ← all u β
      return (d, mkAppN (c ``D.bindQ) #[β, α, acc, lit g.n, m, tm, d, u, k, h, g.h])
    unless ← loud tm do
      let g ← good tm
      let (d, h) ← fn α acc k u
      return (mkBind e β m d, mkAppN (c ``D.bind) #[β, α, acc, lit g.n, m, tm, k, u, d, g.h, h])
    if let some v ← mark? tm then
      let (d, h) ← fn α (← app acc v) k u
      return (mkBind e β m d, mkAppN (c ``D.bindP) #[β, α, acc, v, m, tm, k, u, d, pubsRefl v, h])
    let (dm, hm) ← dec β nil m tm
    let (dk, d, h) ← withLocalDeclD `d pubsTy fun x => do
      let (d, h) ← fn α (← app acc x) k u
      return (← mkLambdaFVars #[x] d, ← mkLambdaFVars #[x] (mkBind e β m d), ← mkLambdaFVars #[x] h)
    return (mkBind e pubsTy dm d, mkAppN (c ``D.bindD) #[β, α, acc, m, tm, dm, k, u, dk, hm, h])
  if e.isAppOfArity ``ite 5 then
    let (d1, h1) ← dec α acc a[3]! ta[3]!; let (d2, h2) ← dec α acc a[4]! ta[4]!
    return (mkAppN (mkConst ``ite [1]) #[resPubs, a[1]!, a[2]!, d1, d2],
      mkAppN (c ``D.ite) #[α, acc, a[3]!, ta[3]!, d1, a[1]!, a[2]!, a[4]!, ta[4]!, d2, h1, h2])
  if e.isAppOf ``uncurry && a.size ≥ 5 then
    let (d, h) ← fn α acc (mkAppN e.getAppFn a[:4]) (mkAppN t.getAppFn ta[:4])
    return (mkAppN d a[4:], mkAppN h a[4:])
  if let (some m, some mt) := (← matchMatcherApp? e, ← matchMatcherApp? t) then
    unless ← simpleMatch m do throwError "match {e}"
    let rs ← (m.alts.zip (mt.alts.zip m.altNumParams)).mapM fun (x, y, k) => lambdaBoundedTelescope x k fun xs b => do
      let (d, h) ← dec α acc b (y.beta xs)
      return (← mkLambdaFVars xs d, ← mkLambdaFVars xs h)
    let md (ds : Array Expr) := withMotive { m with discrs := ds } 1 (rs.map (·.1)) fun _ => pure resPubs
    return (← md m.discrs, ← withMotive m 0 (rs.map (·.2)) fun xs =>
      return mkD α acc { m with discrs := xs }.toExpr { mt with discrs := xs }.toExpr (← md xs))
  if let some (i, f, xs) ← method? e then return ← dec α acc (← resolve i f xs) t
  if let .const f _ := e.getAppFn then
    if t.isAppOf (trOf f) then
      if ← loudDict f ta then
        return ← dec α acc ((← getConstInfo f).value!.beta a) ((← getConstInfo (trOf f)).value!.beta ta)
  let (d, h) ← if e.isAppOfArity ``loop 4 then do
      let (db, h) ← fn (mkApp2 (mkConst ``ControlFlow [0, 0]) a[0]! a[1]!) nil a[2]! ta[3]!
      pure (mkAppN (c ``Dec.loop) #[a[0]!, a[1]!, a[2]!, db, a[3]!],
        mkAppN (c ``D.loop) #[a[0]!, a[1]!, a[2]!, ta[3]!, db, a[3]!, h])
    else do
      let .const f _ := e.getAppFn | throwError "dec: {e}"
      unless t.isAppOf (trOf f) do throwError "dec: {e} with {t}"
      let (ds, hs) ← dicts f ta
      decThm f ds
      pure (mkAppN (c (decOf f)) a, mkAppN (c (soundOf f ds)) (ta ++ hs))
  if acc == nil then return (d, h)
  let k ← withLocalDeclD `d pubsTy fun x => do mkLambdaFVars #[x] (ok (← app acc x))
  return (mkAppN (← bindFn) #[pubsTy, pubsTy, d, k], mkAppN (c ``D.tail) #[α, acc, e, t, d, h])

partial def decThm (f : Name) (ds : List Nat) : MetaM Unit := do
  if (← getEnv).contains (soundOf f ds) then return
  let (dv, ty, v) ← params f ds fun xs es hs => do
    let e := mkAppN (c f) es
    let α := (← inferType e).appArg!
    let (d, h) ← dec α nil ((← getConstInfo f).value!.beta es) ((← getConstInfo (trOf f)).value!.beta xs)
    return (← mkLambdaFVars es d,
      ← mkForallFVars (xs ++ hs) (mkD α nil e (mkAppN (c (trOf f)) xs) (mkAppN (c (decOf f)) es)),
      ← mkLambdaFVars (xs ++ hs) h)
  unless (← getEnv).contains (decOf f) do
    let dv ← instantiateMVars dv
    addDecl <| .defnDecl <| mkDefinitionValEx (decOf f) [] (← inferType dv) dv
      (.regular (getMaxHeight (← getEnv) dv + 1)) .safe [decOf f]
  addDecl <| .thmDecl { toConstantVal := ⟨soundOf f ds, [], ty⟩, value := ← instantiateMVars v }
end

elab "declass " n:num fs:ident* : command => liftTermElabM do
  for f in fs do
    let f ← realizeGlobalConstNoOverloadWithInfo f
    let ds := (← dictPos f).toList.map fun _ => n.getNat
    discard <| goodThm f ds
    if ← loudName (trOf f) then decThm f ds

end Sylvanite.Leak.Decl
