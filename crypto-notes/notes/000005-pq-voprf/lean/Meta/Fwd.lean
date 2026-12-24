import Meta.Decl
import Meta.Simulate
import Sylvanite.Spec.Lemmas.Traced.FwdMore
/-!
Untrusted. `sim_theorem name : Simulates view f t s` (or `∀ .., F R m t s`) infers labels for
everything that `f` calls and builds the proof from the rules of Spec/Lemmas/Traced/FwdMore.
-/
open Lean Meta Elab Command Aeneas.Std

namespace Sylvanite.Leak.Fwd
open Instrument Check Simulate

structure T where (e t s : Expr)
def T.arr (q : T) : Array Expr := #[q.e, q.t, q.s]
def T.app (q : T) (a b : Expr) : T := ⟨mkApp q.e a, mkApp q.t a, mkApp q.s b⟩
def mkF (α : Expr) (l : Lab) (q : T) : MetaM Expr := return mkAppN (c ``F) (#[α, ← rel α l] ++ q.arr)
def weak (α : Expr) (l l' : Lab) (q : T) (h : Expr) : MetaM Expr := do
  if l == l' then return h
  return mkAppN (c ``F.mono) (#[α, ← rel α l, ← rel α l'] ++ q.arr ++ #[← le α l l', h])

def quiet (t : Expr) : MetaM Expr := do
  let g ← Decl.good t {}
  unless g.q do throwError "declassifies: {t}"
  return mkApp3 (c ``Good.quiet) (Decl.lit g.n) t g.h

partial def total (m : Expr) : MetaM Expr := do
  let m := head m
  let a := m.getAppArgs
  let all (α f : Expr) : MetaM Expr := withLocalDeclD `a α fun x => do mkLambdaFVars #[x] (← total (mkApp f x))
  if m.isLet then return ← total (m.letBody!.instantiate1 m.letValue!)
  if m.isAppOfArity ``Result.ok 2 || m.isAppOfArity ``lift 2 then return mkApp2 (c ``Total.ok) a[0]! a[1]!
  if m.isAppOfArity ``Bind.bind 6 then
    return mkAppN (c ``Total.bind) #[a[2]!, a[3]!, a[4]!, a[5]!, ← total a[4]!, ← all a[2]! a[5]!]
  if m.isAppOf ``alloc.vec.CloneVec.clone then
    return mkAppN (c ``Total.vec) #[a[0]!, a[1]!, ← all a[0]! (← mkProjection a[1]! `clone), a[2]!]
  if m.isAppOf ``core.array.CloneArray.clone then
    return mkAppN (c ``Total.array) #[a[0]!, a[2]!, a[1]!, ← all a[0]! (← mkProjection a[2]! `clone), a[3]!]
  if let some (i, f, xs) ← method? m then return ← total (← resolve i f xs)
  let some m' ← unfoldDefinition? m | throwError "not total: {m}"
  total m'

def okOf (α e e' : Expr) (f : Name) : Check.M Expr := do
  if let .ok h ← eqOf e e' then return mkApp4 (c ``Ok.ofEq) α e e' h
  for lem in ← lemmas `OK f do
    let (xs, g) ← openLemma lem
    if ← withReducible (isDefEq g.appFn!.appArg! e <&&> isDefEq g.appArg! e') then
      discard <| discharge xs fun _ _ ty => forallBoundedTelescope ty (some 1) fun a b => do mkLambdaFVars a (← total b.appArg!)
      return ← instantiateMVars (mkAppN (mkConst lem) (xs.map (·.2)))
  return mkApp4 (c ``Ok.ofTotal) α e e' (← total e')

/-- Writes out the state types of sponge.rs, so that no kernel compares the sponges over two permutations. -/
def plainState (e : Expr) : MetaM Expr := do
  let is (x : Expr) := x.isAppOfArity `sylvanite_core.Hasher.toHashState 1 && x.appArg!.isAppOf `sylvanite_core.Hasher.sponge_rs
  let some x := e.find? is | return e
  let s ← withLocalDeclD `p (mkConst `sylvanite_core.Perm) fun p =>
    withTransparency .all (whnf (mkApp x.appFn! (mkApp x.appArg!.appFn! p)))
  return e.replace fun x => if is x then some s else none

initialize thms : IO.Ref (Std.HashMap (Name × Array (Expr × Expr) × Array Lab) (Name × Lab)) ← IO.mkRef {}

mutual
partial def walk (α : Expr) (q : T) : Check.M (Lab × Expr) := do
  let q : T := ⟨head q.e, head q.t, head q.s⟩
  let ⟨e, t, s⟩ := q
  let a := e.getAppArgs; let ta := t.getAppArgs; let sa := s.getAppArgs
  if t.isAppOf ``Tr.pre then
    let (l, h) ← walk α ⟨e, ta[1]!, sa[2]!⟩
    return (l, mkAppN (c ``F.pre) #[α, ← rel α l, ta[0]!, sa[1]!, e, ta[1]!, sa[2]!, ← eqTr ta[0]! sa[1]!, ← quiet ta[0]!, h])
  if t.isAppOf ``Tr.arm then
    let (l, h) ← walk α ⟨e, ta[1]!, sa[2]!⟩
    return (l, mkAppN (c ``F.arm) #[α, ← rel α l, ta[0]!, e, ta[1]!, sa[2]!, h])
  if t.isAppOf ``Tr.call then
    let (l, h) ← walk α ⟨e, ta[0]!, sa[1]!⟩
    return (l, mkAppN (c ``F.call) #[α, ← rel α l, e, ta[0]!, sa[1]!, h])
  if let .letE _ _ v b _ := e then
    let s := if v.isAppOf ``alloc.vec.Vec.deref then s else s.letBody!.instantiate1 s.letValue!
    return ← walk α ⟨b.instantiate1 v, t.letBody!.instantiate1 v, s⟩
  if e.isAppOfArity ``Bind.bind 6 then return ← bind α q
  if e.isAppOfArity ``Result.fail 2 then return (.bot, mkAppN (c ``F.fail) #[α, a[1]!, t, s])
  if e.isAppOfArity ``ite 5 then
    let h ← needEq "the branch" a[1]! sa[1]!
    let qa : T := ⟨a[3]!, ta[3]!, sa[3]!⟩; let qb : T := ⟨a[4]!, ta[4]!, sa[4]!⟩
    let (la, ha) ← walk α qa; let (lb, hb) ← walk α qb
    let l ← join α la lb
    return (l, mkAppN (c ``F.ite) #[α, ← rel α l, a[1]!, sa[1]!, a[2]!, sa[2]!, a[3]!, a[4]!, ta[3]!, ta[4]!, sa[3]!, sa[4]!,
      h, ← weak α la l qa ha, ← weak α lb l qb hb])
  if e.isAppOfArity ``loop 4 then return ← loop' α q
  if let some m ← matchMatcherApp? e then return ← matcher α q m
  if s.isConstOf ``Sim.public64 then return (.pub, mkApp (c ``F.public64) a[0]!)
  if s.isConstOf ``Sim.public_bool then return (.pub, mkApp (c ``F.public_bool) a[0]!)
  if s.isAppOf ``Sim.arith then
    let e' := sa[2]!; let t' := sa[3]!
    if let .ok h ← eqOf e e' then
      let (l, j) ← Check.walk α ⟨e, t, e', t'⟩
      return (l, mkAppN (c ``F.arith) #[α, ← rel α l, sa[1]!, e, t, e', t', j, ← quiet t, mkApp4 (c ``Ok.ofEq) α e e' h])
    return (.top, mkAppN (c ``F.arithTop) #[α, sa[1]!, e, e', t, t', ← eqTr t t', ← quiet t])
  let .const f _ := e.getAppFn | throwError "walk: {e}"
  if let some (i, g, xs) ← method? e then
    unless (← getEnv).contains (primOf f) || (← (isFree e).run {}) do
      if i.isAppOf ``Pair.left then return ← hashCall i.appArg!.appArg! g.getAppFn.constName! xs sa[sa.size - xs.size:]
      if i.isApp && i.appArg!.isFVar && (← isProjectionFn i.getAppFn.constName!) then
        return ← hashCall i.appArg! g.getAppFn.constName! xs sa[sa.size - xs.size:]
      return ← walk α ⟨← resolve i g xs, t, s⟩
  if s.isAppOf ``Sim.prim then
    let e' := sa[1]!; let t' := sa[2]!
    let (l, j) ← Check.walk α ⟨e, t, e', t'⟩
    return (l, mkAppN (c ``F.prim) #[α, ← rel α l, e, t, e', t', j, ← quiet t, ← okOf α e e' f])
  call α q f

partial def hashCall (p : Expr) (f : Name) (xs ys : Array Expr) : Check.M (Lab × Expr) := do
  let B := (← inferType p).constName!
  let mut h := mkApp (mkConst (B ++ .mkSimple ((if B == ``PairF then "f_" else "") ++ f.getString!))) p
  for x in xs, y in ys do h := mkApp2 h x y
  repeat
    let ty ← inferType h
    unless ty.isForall do return (← parse none ty.getAppArgs[1]!, h)
    let d := ty.bindingDomain!
    let x := d.appFn!.appArg!; let y := d.appArg!
    let (l, r) ← pureRel x y
    h := mkApp h (← coerce (← inferType x) l (← parse none d.appFn!.appFn!) x y r)
  unreachable!

partial def bind (β : Expr) (q : T) : Check.M (Lab × Expr) := do
  let a := q.e.getAppArgs; let ta := q.t.getAppArgs; let sa := q.s.getAppArgs
  let α := a[2]!; let m := a[4]!
  let k : T := ⟨a[5]!, ta[3]!, sa[3]!⟩
  if m.isAppOfArity ``lift 2 && m.appArg!.isAppOf ``Aeneas.Std.Array.to_slice then
    let v := m.appArg!; let v' := sa[2]!.appFn!.appArg!.appArg!
    let (S, h) ← walk β (k.app v v')
    return (S, mkAppN (c ``F.bindLift) (#[α, β, ← rel β S, v, v'] ++ k.arr ++ #[h]))
  if m.isAppOf ``sylvanite_ct.public_slice then
    let x := m.appArg!
    let k' := k.app (c ``Unit.unit) x
    let mut env ← read
    if x.isAppOf ``alloc.vec.Vec.deref then
      let h ← mkAppM ``vec_eq #[x.appArg!]
      env := env.insert x.appArg! ((← inferType h).appArg!, .pub, h)
    else if x.isAppOf ``Aeneas.Std.Array.to_slice then
      if let some y := (head k'.s).find? fun y => y.isAppOfArity ``Aeneas.Std.Array.from_slice 4 && y.appArg! == x then
        env := env.insert x.appArg! (y, .pub, ← mkAppM ``array_eq #[x.appArg!, y.appFn!.appArg!])
    let (S, h) ← walk β k' env
    return (S, mkAppN (c ``F.public_slice) (#[β, ← rel β S, sa[2]!.appArg!, x] ++ k.arr ++ #[h]))
  let qm : T := ⟨m, ta[1]!, sa[2]!⟩
  let (l0, j) ← walk α qm
  let l ← norm α l0
  let j ← weak α l0 l qm j
  if l == .pub then
    let (S, h) ← withLocalDeclD `a α fun x => do
      let (S, h) ← walk β (k.app x x); return (S, ← mkLambdaFVars #[x] h)
    return (S, mkAppN (c ``F.bindEq) (#[α, β, ← rel β S] ++ qm.arr ++ k.arr ++ #[j, h]))
  let (S, h) ← intro α l (fun S x y => mkF β S (k.app x y)) fun x y => walk β (k.app x y)
  return (S, mkAppN (c ``F.bind) (#[α, β, ← rel α l, ← rel β S] ++ qm.arr ++ k.arr ++ #[j, h]))

partial def loop' (β : Expr) (q : T) : Check.M (Lab × Expr) := do
  let a := q.e.getAppArgs
  let α := a[0]!; let x := a[3]!; let x' := q.s.appArg!
  let b : T := ⟨a[2]!, q.t.getAppArgs[3]!, q.s.appFn!.appArg!⟩
  let cf := mkApp2 (mkConst ``ControlFlow [0, 0]) α β
  let (l0, h0) ← pureRel x x'
  let mut I ← norm α l0
  repeat
    let next ← IO.mkRef I
    let I0 := I
    let (S, h) ← intro α I0 (fun S y y' => mkF cf S (b.app y y')) fun y y' => do
      let (l, h) ← walk cf (b.app y y')
      let .data [[c], [d]] ← expand cf l | throwError "LEAK: the loop exit is secret"
      let I' ← join α I0 c
      next.set I'
      let S := Lab.data [[I'], [← norm β d]]
      return (S, ← weak cf l S (b.app y y') h)
    I ← next.get
    if I == I0 then
      let .data [_, [d]] := S | unreachable!
      return (d, mkAppN (c ``F.loop) (#[α, β, ← rel α I, ← rel β d] ++ b.arr ++ #[x, x', h, ← coerce α l0 I x x' h0]))
  unreachable!

partial def matcher (α : Expr) (q : T) (m : MatcherApp) : Check.M (Lab × Expr) := do
  let #[d] := m.discrs | throwError "match on several values"
  let some m' ← matchMatcherApp? q.s | throwError "matcher"
  let d' := m'.discrs[0]!
  let at' (x y : Expr) : MetaM T := return ⟨← reduce q.e x, ← reduce q.t x, ← reduce q.s y⟩
  let un (x y : Expr) : MetaM T := return ⟨← setDiscr q.e x, ← setDiscr q.t x, ← setDiscr q.s y⟩
  if m.alts.size == 1 then return ← walk α (← at' (← eta d) (← eta d'))
  let ty ← inferType d
  let .ind _ ls ps ts _ ← shape ty | return ← literal α q m m'
  if (← ctor? d).isSome && (← ctor? d').isSome then return ← walk α (← at' d d')
  let mk (i : Nat) (xs : Array Expr) := mkAppN (mkAppN (mkConst ts[i]!.1 ls) ps) xs
  if d == d' then
    let rs ← ts.mapIdxM fun i t => withVars t.2 fun xs => do
      let (l, h) ← walk α (← at' (mk i xs) (mk i xs)); return (l, ← mkLambdaFVars xs h)
    let S ← rs.foldlM (fun s r => join α s r.1) .bot
    let motive ← withLocalDeclD `z ty fun z => do mkLambdaFVars #[z] (← mkF α S (← un z z))
    return (S, ← cases ty 0 motive d fun i xs x => do weak α rs[i]!.1 S (← un x x) (mkAppN rs[i]!.2 xs))
  let (l0, h0) ← pureRel d d'
  let .data cs ← expand ty l0 | throwError "LEAK: match on the secret {d}"
  let h0 ← coerce ty l0 (.data cs) d d' h0
  let R ← rel ty (.data cs)
  let rs ← ts.mapIdxM fun i t => withVars t.2 fun xs => withVars t.2 fun ys =>
    withLocalDeclD `h (mkApp2 R (mk i xs) (mk i ys)) fun h => do
      let cp ← comps ty cs i xs ys
      if let some j := (cs[i]!).idxOf? .bot then
        return (Lab.bot, ← mkLambdaFVars (xs ++ ys ++ #[h]) (mkApp2 (mkConst ``False.elim [0])
          (← mkF α .bot (← un (mk i xs) (mk i ys))) (conjGet cp j h)))
      let env := (List.range xs.size).foldl (fun (env : Env) j => env.insert xs[j]! (ys[j]!, (cs[i]!)[j]!, conjGet cp j h)) (← read)
      let (l, p) ← withReader (fun _ => env) do walk α (← at' (mk i xs) (mk i ys))
      return (l, ← mkLambdaFVars (xs ++ ys ++ #[h]) p)
  let S ← rs.foldlM (fun s r => join α s r.1) .bot
  let P ← withVars #[ty, ty] fun z => do mkLambdaFVars z (← mkF α S (← un z[0]! z[1]!))
  let p ← elimRel ty cs P fun i xs ys h => do
    weak α rs[i]!.1 S (← un (mk i xs) (mk i ys)) (mkAppN rs[i]!.2 (xs ++ ys ++ #[h]))
  return (S, mkApp3 p d d' h0)

/-- A match of a public number against literals. -/
partial def literal (α : Expr) (q : T) (m ms : MatcherApp) : Check.M (Lab × Expr) := do
  let d := m.discrs[0]!
  let hd ← needEq "the match" d ms.discrs[0]!
  let some mt ← matchMatcherApp? q.t | throwError "matcher"
  let alt (i : Nat) (x : Expr) : T := ⟨mkApp m.alts[i]! x, mkApp mt.alts[i]! x, mkApp ms.alts[i]! x⟩
  let rs ← m.alts.mapIdxM fun i a => withLocalDeclD `x a.bindingDomain! fun x => do
    let (l, h) ← walk α (alt i x); return (l, ← mkLambdaFVars #[x] h)
  let S ← rs.foldlM (fun s r => join α s r.1) .bot
  let hs ← rs.mapIdxM fun i r => withLocalDeclD `x m.alts[i]!.bindingDomain! fun x => do
    mkLambdaFVars #[x] (← weak α r.1 S (alt i x) (mkApp r.2 x))
  let g ← withLocalDeclD `z (← inferType d) fun z => do
    mkForallFVars #[z] (← mkF α S ⟨← setDiscr q.e z, ← setDiscr q.t z, ← setDiscr q.s z⟩)
  let mv ← mkFreshExprSyntheticOpaqueMVar g
  let (_, goal) ← mv.mvarId!.intro1
  let some goals ← splitTarget? goal | throwError "split {g}"
  for goal in goals, h in hs do goal.withContext do
    let (xs, _, b) ← forallMetaBoundedTelescope (← inferType h) 1
    unless ← isDefEq b (← goal.getType) do throwError "literal match {b} {goal}"
    unless ← xs[0]!.mvarId!.isAssigned do xs[0]!.mvarId!.assign (← mkDefault (← inferType xs[0]!))
    goal.assign (mkApp h xs[0]!)
  let s ← setDiscr q.s d
  let f ← withLocalDeclD `z (← inferType d) fun z => do mkLambdaFVars #[z] (← setDiscr q.s z)
  return (S, mkAppN (c ``F.castR) #[α, ← rel α S, q.e, q.t, s, q.s, ← mkCongrArg f hd, mkApp (← instantiateMVars mv) d])

partial def call (α : Expr) (q : T) (f : Name) : Check.M (Lab × Expr) := do
  for d in ← getLCtx do
    if d.type.isAppOfArity ``F 5 && d.type.getAppArgs[2]!.isAppOf f then
      let g := mkAppN d.type.getAppFn (d.type.getAppArgs[:2].toArray ++ q.arr)
      if ← withReducible (isDefEq g d.type) <||> isDefEq g d.type then
        return (← parse none d.type.getAppArgs[1]!, d.toExpr)
  -- A call that is assumed for all public arguments.
  if q.s.getAppFn.isFVar then
    for d in ← getLCtx do
      let b := d.type.getForallBody
      if d.type.isForall && b.isAppOfArity ``F 5 && b.getAppArgs[2]!.isAppOf f then
        let k := d.type.getForallBinderNames.length
        let es := q.e.getAppArgs; let ss := q.s.getAppArgs
        let xs := es[es.size - k:].toArray; let ys := ss[ss.size - k:].toArray
        let h := mkAppN d.toExpr xs
        let ty ← inferType h
        let e ← congrN (mkAppN q.s.getAppFn ss[:ss.size - k]) (← (xs.zip ys).mapM fun (x, y) => do
          mkExpectedTypeHint (← needEq "the argument" x y) (← mkEq x y))
        return (← parse none ty.getAppArgs[1]!, mkAppN (c ``F.castR)
          #[α, ty.getAppArgs[1]!, q.e, q.t, ty.getAppArgs[4]!, q.s, e, h])
  -- Functions that lead to an assumed call are opened in place.
  for d in ← getLCtx do
    if d.type.getForallBody.isAppOfArity ``F 5 then
      if ← reaches f d.type.getForallBody.getAppArgs[2]!.getAppFn.constName! then
        return ← walk α ⟨← unfoldDefinition q.e, ← unfoldDefinition q.t, ← unfoldDefinition q.s⟩
  let ts := q.t.getAppArgs; let ss := q.s.getAppArgs
  unless q.t.isAppOf (trOf f) && q.s.isAppOf (simOf f) do throwError "call {q.e} with {q.t} and {q.s}"
  let info ← getFunInfo (c (trOf f))
  let res := (← getFunInfo (c f)).resultDeps
  -- 0: data, 1: fixed, 2: traces of a dictionary, 3: its simulators. ls pads ts to the arguments of the simulator.
  let mut kind := #[]; let mut ls := #[]; let mut n := 0
  let names := (← getConstInfo (trOf f)).type.getForallBinderNames.toArray
  for x in ts, p in info.paramInfo, nm in names do
    if kind.back? == some 1 then
      unless (← methods ls.back!).isEmpty do
        kind := kind ++ #[2, 3]; ls := ls ++ #[x, x]; continue
    kind := kind.push (← if p.hasFwdDeps || nm.toString.front.isUpper || res.contains n || (← inferType x).isSort || !(← methods x).isEmpty then pure 1 else pure 0)
    ls := ls.push x; n := n + 1
  let pick (xs : Array Expr) (k : Nat) := (xs.zip kind).filterMap fun (x, j) => if j < k then some x else none
  let mk (xs ys : Array Expr) : T := ⟨mkAppN (c f) (pick xs 2), mkAppN (c (trOf f)) (pick xs 3), mkAppN (c (simOf f)) ys⟩
  let mut fixed := #[]; let mut labs := #[]; let mut args := #[]; let mut mid := #[]; let mut eqs := #[]
  for x in ls, y in ss, k in kind do
    if k != 0 then fixed := fixed.push (x, y); mid := mid.push y; continue
    let ty ← inferType x
    let (l0, h) ← pureRel x y
    let l ← norm ty l0
    let h ← coerce ty l0 l x y h
    labs := labs.push l
    if l == .pub then
      args := args.push x; mid := mid.push x
      if x != y then eqs := eqs.push (mid.size - 1, ← mkExpectedTypeHint h (← mkEq x y))
    else args := args ++ #[x, y, h]; mid := mid.push y
  let gs := (fixed.foldl (fun s x => collectFVars (collectFVars s x.1) x.2) {}).fvarIds.map mkFVar
  for g in gs do unless (← inferType g).isConst do throwError "fixed argument {g}"
  let (nm, S) ← context f kind gs fixed labs mk
  let h := mkAppN (c nm) (gs ++ args)
  if eqs.isEmpty then return (S, h)
  withVars (← eqs.mapM fun x => inferType ls[x.1]!) fun zs => do
    let z := mk ls ((eqs.zip zs).foldl (fun xs (x, z) => xs.set! x.1 z) mid)
    let h1 ← congrN (← mkLambdaFVars zs z.s) (eqs.map (·.2))
    return (S, mkAppN (c ``F.castR) #[α, ← rel α S, q.e, q.t, (mk ls mid).s, q.s, h1, h])

partial def reaches (f g : Name) : MetaM Bool := do
  if f == g then return true
  unless ← translated f do return false
  let some v := (← getConstInfo f).value? | return false
  v.getUsedConstants.anyM (reaches · g)

partial def context (f : Name) (kind : Array Nat) (gs : Array Expr) (fixed : Array (Expr × Expr)) (labs : Array Lab)
    (mk : Array Expr → Array Expr → T) : MetaM (Name × Lab) := do
  let key := (f, fixed.map (fun x => (x.1.abstract gs, x.2.abstract gs)), labs)
  if let some r := (← thms.get)[key]? then return r
  let rec go (ty : Expr) (i : Nat) (fx : List (Expr × Expr)) (ls : List Lab) (xs ys vs : Array Expr) :
      Check.M (Lab × Expr × Expr) := do
    if i == kind.size then
      let q := mk xs ys
      let α := (← inferType q.e).appArg!
      let (l0, h) ← walk α ⟨← withTransparency .all (unfoldDefinition q.e), ← unfoldDefinition q.t, ← unfoldDefinition q.s⟩
      let l ← norm α l0
      return (l, ← mkForallFVars vs (← mkF α l q), ← mkLambdaFVars vs (← weak α l0 l q h))
    if kind[i]! != 0 then
      let ty := if kind[i]! == 3 then ty else ty.bindingBody!.instantiate1 fx.head!.1
      return ← go ty (i + 1) fx.tail ls (xs.push fx.head!.1) (ys.push fx.head!.2) vs
    let d := ty.bindingDomain!; let n := ty.bindingName!
    withLocalDeclD n d fun x => do
      let next := go (ty.bindingBody!.instantiate1 x) (i + 1) fx ls.tail
      if ls.head! == .pub then return ← next (xs.push x) (ys.push x) (vs.push x)
      withLocalDeclD (n.appendAfter "'") d fun y => do
        withLocalDeclD `h (mkApp2 (← rel d ls.head!) x y) fun h =>
          withReader (·.insert x (y, ls.head!, h)) (next (xs.push x) (ys.push y) (vs ++ #[x, y, h]))
  let lctx ← gs.foldlM (fun (l : LocalContext) g => return l.addDecl (← g.fvarId!.getDecl)) {}
  let ti ← getConstInfo (trOf f)
  let (l, ty, v) ← try withLCtx lctx {} (go ti.type 0 fixed.toList labs.toList #[] #[] gs {})
    catch ex => throwError "in {f} {" ".intercalate (labs.toList.map Lab.str)}:\n{ex.toMessageData}"
  let nm := (← getMainModule) ++ `fw ++ Name.mkSimple s!"n{(← thms.get).size}"
  addDecl <| .thmDecl { toConstantVal := ⟨nm, [], ← plainState ty⟩, value := ← plainState (← instantiateMVars v) }
  thms.modify (·.insert key (nm, l))
  return (nm, l)
end

/-- Opens the names of dictionaries. -/
def openDicts (e : Expr) : MetaM Expr := Meta.transform e (pre := fun e => do
  let .const n _ := e.getAppFn | return .continue
  if (`Sylvanite.Leak.Of).isPrefixOf n || n matches .str _ "traces" || n matches .str _ "sims" then
    if ← forallTelescope (← getConstInfo n).type fun _ b => return b.isAppOf ``Prod || b.isAppOf ``HashTr then
      return .visit (← unfoldDefinition e).headBeta
  return .continue)

/-- A proof that two views are equal. -/
partial def viewEq (a b : Expr) : Check.M Expr := do
  let red (a : Expr) : MetaM Expr := do
    let a := head a
    let some m ← matchMatcherApp? a | return a
    if m.alts.size > 1 && (← ctor? m.discrs[0]!).isNone then return a
    return head (← reduce a (← eta m.discrs[0]!))
  let a ← red a; let b ← red b
  if a == b then return ← mkEqRefl a
  if let (some m, some m') := (← matchMatcherApp? a, ← matchMatcherApp? b) then
    let x := m.discrs[0]!; let y := m'.discrs[0]!
    let ty ← inferType x
    let .ind _ ls ps ts _ ← shape ty | throwError "view {a}"
    let (l, h) ← pureRel x y
    let .data cs ← expand ty l | throwError "LEAK: the kind of the result {x} is secret"
    let P ← withVars #[ty, ty] fun z => do mkLambdaFVars z (← mkEq (← setDiscr a z[0]!) (← setDiscr a z[1]!))
    let env ← read
    let p ← elimRel ty cs P fun i xs ys h => do
      let mk (xs : Array Expr) := mkAppN (mkAppN (mkConst ts[i]!.1 ls) ps) xs
      let cp ← comps ty cs i xs ys
      if let some j := (cs[i]!).idxOf? .bot then
        return mkApp2 (mkConst ``False.elim [0]) (P.beta #[mk xs, mk ys]) (conjGet cp j h)
      let env := (List.range xs.size).foldl (fun (e : Env) j => e.insert xs[j]! (ys[j]!, (cs[i]!)[j]!, conjGet cp j h)) env
      hint (← reduce a (mk xs)) (← reduce a (mk ys)) env
    return mkApp3 p x y (← coerce ty l (.data cs) x y h)
  if let (some (k, xs), some (k', ys)) := (← ctor? a, ← ctor? b) then
    if k.name == k'.name then
      return ← congrN (mkAppN a.getAppFn a.getAppArgs[:k.numParams]) (← (xs.zip ys).mapM fun (x, y) => hint x y)
  let .const n _ := a.getAppFn | needEq "the result" a b
  unless a.isApp && b.isApp do return ← needEq "the result" a b
  let x := a.appArg!; let y := b.appArg!
  if n == ``lens || n == ``lens₃ then
    let (l, h) ← pureRel x y
    let l' := if n == ``lens then Lab.seq (.seq .top) else .seq (.seq (.seq .top))
    return mkApp4 (c (n ++ `eq)) a.appFn!.appArg! x y (← coerce (← inferType x) l l' x y h)
  if n == ``mapV || n == ``mapS then
    let #[α, β, f, _] := a.getAppArgs | throwError "view {a}"
    let ty ← inferType x
    let (l, h) ← pureRel x y
    let .seq e ← expand ty l | throwError "LEAK: the length of the result {x} is secret"
    let R ← rel α e
    let env ← read
    let k ← withVars #[α, α] fun z => withLocalDeclD `h (mkApp2 R z[0]! z[1]!) fun r => do
      let u := mkApp f z[0]!; let v := mkApp f z[1]!
      mkLambdaFVars (z.push r) (← if e == .bot then pure (mkApp2 (mkConst ``False.elim [0]) (← mkEq u v) r)
        else hint u v (env.insert z[0]! (z[1]!, e, r)))
    return mkAppN (c (n ++ `eq)) #[α, R, β, f, x, y, k, ← coerce ty l (.seq e) x y h]
  if (`Sylvanite.Leak).isPrefixOf n && (← isProjectionFn n) then
    let (l, h) ← pureRel x y
    return ← coerce (← inferType x) l (.opq n) x y h
  if n == ``Option.map || (`Sylvanite.Leak).isPrefixOf n then
    return ← viewEq (← unfoldDefinition a) (← unfoldDefinition b)
  needEq "the result" a b
where hint (a b : Expr) : Check.M Expr := do mkExpectedTypeHint (← viewEq a b) (← mkEq a b)

partial def prove (ty : Expr) : MetaM Expr := forallTelescope ty fun xs g => do
  if g.isAppOf ``Simulates then
    let #[X, V, α, view, f, t, s] := g.getAppArgs | unreachable!
    let h := mkAppN (c ``Simulates.of) #[α, X, V, view, f, t, s]
    return ← mkLambdaFVars xs (mkApp h (← prove (← inferType h).bindingDomain!))
  if g.isAppOf ``SimulatesTo then
    let #[X, V, W, α, view, out, f, t, s] := g.getAppArgs | unreachable!
    let h := mkAppN (c ``SimulatesTo.of) #[α, X, V, W, view, out, f, t, s]
    return ← mkLambdaFVars xs (mkApp h (← prove (← inferType h).bindingDomain!))
  let mut env : Env := {}
  for x in xs do
    if ← isProof x then env ← hyp x (← inferType x) env
  let a := g.getAppArgs
  let q : T := ⟨← openDicts a[2]!, ← openDicts a[3]!, ← openDicts a[4]!⟩
  let (l, h) ← walk a[0]! q env
  if a[1]!.isLambda then
    let k ← withVars #[a[0]!, a[0]!] fun z => do
      withLocalDeclD `h (mkApp2 (← rel a[0]! l) z[0]! z[1]!) fun r => do
        let some (_, u, v) := (a[1]!.beta z).eq? | throwError "relation"
        mkLambdaFVars (z.push r) (← viewEq u v (({} : Env).insert z[0]! (z[1]!, l, r)))
    return ← mkLambdaFVars xs (mkAppN (c ``F.mono) (#[a[0]!, ← rel a[0]! l, a[1]!] ++ q.arr ++ #[k, h]))
  mkLambdaFVars xs (← weak a[0]! l (← parse none a[1]!) q h)

elab "sim_theorem " n:ident " : " t:term : command => liftTermElabM do
  let ty ← instantiateMVars (← Term.elabTermAndSynthesize t (mkSort 0))
  addDecl <| .thmDecl { toConstantVal := ⟨(← getCurrNamespace) ++ n.getId, [], ty⟩, value := ← plainState (← instantiateMVars (← prove ty)) }

/-- `depth_theorem name : ∀ .., depth t ≤ n`. -/
elab "depth_theorem " n:ident " : " t:term : command => liftTermElabM do
  let ty ← instantiateMVars (← Term.elabTermAndSynthesize t (mkSort 0))
  let v ← forallTelescope ty fun xs g => do
    let t ← openDicts g.appFn!.appArg!.appArg!
    let h ← Decl.good t {}
    let some k := g.appArg!.nat? | throwError "bound"
    if h.n > k then throwError "the depth found is {h.n}"
    mkLambdaFVars xs (mkApp4 (c ``Good.depth_le) (toExpr h.q) (Decl.lit k) t (h.to h.q k t))
  addDecl <| .thmDecl { toConstantVal := ⟨(← getCurrNamespace) ++ n.getId, [], ty⟩, value := ← instantiateMVars v }

end Sylvanite.Leak.Fwd
