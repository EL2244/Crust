import Meta.Pure
/-!
Untrusted. `leak_theorem name : ∀ .., J R (f x) (f.tr x) (f y) (f.tr y)` (or `SameTrace`) infers
labels for everything that `f` calls and builds the proof from the rules of Spec/Lemmas/Traced (LogicMore, More).
-/
open Lean Meta Elab Command Aeneas.Std

namespace Sylvanite.Leak.Check
open Instrument

/-- The two runs: program and trace of each. -/
structure Q where (e t e' t' : Expr)
def Q.arr (q : Q) : Array Expr := #[q.e, q.t, q.e', q.t']
def Q.map (q : Q) (f : Expr → Expr) : Q := ⟨f q.e, f q.t, f q.e', f q.t'⟩
def Q.app (q : Q) (a a' : Expr) : Q := ⟨mkApp q.e a, mkApp q.t a, mkApp q.e' a', mkApp q.t' a'⟩
def mkJ (α : Expr) (l : Lab) (q : Q) : MetaM Expr := return mkAppN (mkConst ``J) (#[α, ← rel α l] ++ q.arr)
def weaken (α : Expr) (l l' : Lab) (q : Q) (h : Expr) : MetaM Expr := do
  if l == l' then return h
  return mkAppN (mkConst ``J.mono) (#[α, ← rel α l, ← rel α l'] ++ q.arr ++ #[← le α l l', h])

/-- Beta, and the entries of dictionaries. -/
partial def head (t : Expr) : Expr :=
  let t := t.consumeMData.headBeta
  let f := t.getAppFn; let a := t.getAppArgs
  if (f.isConstOf ``Prod.fst || f.isConstOf ``Prod.snd) && a.size ≥ 3 then
    let p := head a[2]!
    if p.isAppOfArity ``Prod.mk 4 then
      head (mkAppN (if f.isConstOf ``Prod.fst then p.appFn!.appArg! else p.appArg!) a[3:])
    else t
  else if f.isConstOf ``uncurry && a.size ≥ 5 then
    let p := a[4]!
    let (x, y) := if p.isAppOfArity ``Prod.mk 4 then (p.appFn!.appArg!, p.appArg!) else (.proj ``Prod 0 p, .proj ``Prod 1 p)
    head (mkAppN a[3]! (#[x, y] ++ a[5:]))
  else t

partial def eta (d : Expr) : MetaM Expr := do
  let ty ← inferType d
  let .ind n ls ps cs true ← shape ty | return d
  let xs ← match ← ctor? d with | some (_, xs) => pure xs | none => fields ty d
  return mkAppN (mkAppN (mkConst cs[0]!.1 ls) ps) (← if n == ``Prod then xs.mapM eta else pure xs)

def setDiscr (e d : Expr) : MetaM Expr := do
  let some m ← matchMatcherApp? e | throwError "matcher {e}"
  return { m with discrs := #[d] }.toExpr

def reduce (e d : Expr) : MetaM Expr := do
  let .reduced r ← reduceMatcher? (← setDiscr e d) | throwError "cannot reduce {e} at {d}"
  return r

/-- A proof of ∀ a a', rel l a a' → P S a a', and the S that k finds. -/
partial def intro (ty : Expr) (l : Lab) (P : Lab → Expr → Expr → MetaM Expr)
    (k : Expr → Expr → M (Lab × Expr)) : M (Lab × Expr) := do
  let motive (S : Lab) : MetaM Expr := withVars #[ty, ty] fun ab => do mkLambdaFVars ab (← P S ab[0]! ab[1]!)
  if l == .pub then
    let (S, h) ← withLocalDeclD `a ty fun a => do let (S, h) ← k a a; return (S, ← mkLambdaFVars #[a] h)
    return (S, mkApp3 (mkConst ``introEq) ty (← motive S) h)
  if let (.data [[l1, l2]], .ind ``Prod _ #[α, β] ..) := (l, ← shape ty) then
    let mk (a b : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) α β a b
    let R2 ← rel β l2
    let (S, h) ← intro α l1
      (fun S a a' => withVars #[β, β] fun b => do
        mkForallFVars b (mkForall `h .default (mkApp2 R2 b[0]! b[1]!) (← P S (mk a b[0]!) (mk a' b[1]!))))
      fun a a' => intro β l2 (fun S b b' => P S (mk a b) (mk a' b')) fun b b' => k (mk a b) (mk a' b')
    return (S, mkAppN (mkConst ``introProd) #[α, β, ← rel α l1, R2, ← motive S, h])
  withVars #[ty, ty] fun ab => do
    withLocalDeclD `h (mkApp2 (← rel ty l) ab[0]! ab[1]!) fun h => do
      let (S, p) ← withReader (·.insert ab[0]! (ab[1]!, l, h)) (k ab[0]! ab[1]!)
      return (S, ← mkLambdaFVars (ab.push h) p)

def unfoldPrim (t : Expr) : MetaM Expr := do
  if let .const n _ := t.getAppFn then
    if (`Sylvanite.Leak.Prim).isPrefixOf n then return ← unfoldDefinition t
  return t

def eqTr (t t' : Expr) : M Expr := do
  if t == t' then mkEqRefl t else needEq "the event" (← unfoldPrim t) (← unfoldPrim t')

register_option leak.hashSecret : Bool := { defValue := false, descr := "treat the results of Keccak as secret" }
initialize hashyRef : IO.Ref (NameMap Bool) ← IO.mkRef {}
partial def hashy (n : Name) : MetaM Bool := do
  if n == `sylvanite_core.keccak.f1600 || n == `sylvanite_core.keccak.f1600x4 then return true
  if let some b := (← hashyRef.get).find? n then return b
  let b ← if ← translated n then (match (← getConstInfo n).value? with
    | some v => v.getUsedConstants.anyM hashy | none => pure false) else pure false
  hashyRef.modify (·.insert n b); return b
def mentions (e : Expr) : MetaM Bool := do
  if leak.hashSecret.get (← getOptions) then e.getUsedConstants.anyM hashy else return false

mutual
partial def walk (α : Expr) (q : Q) : M (Lab × Expr) := do
  let q := q.map head
  let ⟨e, t, e', t'⟩ := q
  if e == e' && t == t' && !borrow α && !(← mentions e) then return (.pub, mkApp3 (mkConst ``J.refl) α e t)
  let c (n : Name) := mkConst n
  let ta := t.getAppArgs; let ta' := t'.getAppArgs
  let a := e.getAppArgs; let a' := e'.getAppArgs
  if t.isAppOf ``Tr.pre then
    let (l, h) ← walk α ⟨e, ta[1]!, e', ta'[1]!⟩
    return (l, mkAppN (c ``J.pre) #[α, ← rel α l, ta[0]!, ta'[0]!, e, ta[1]!, e', ta'[1]!, ← eqTr ta[0]! ta'[0]!, h])
  if t.isAppOf ``Tr.arm then
    let (l, h) ← walk α ⟨e, ta[1]!, e', ta'[1]!⟩
    return (l, mkAppN (c ``J.arm) #[α, ← rel α l, ta[0]!, e, ta[1]!, e', ta'[1]!, h])
  if t.isAppOf ``Tr.call then
    let (l, h) ← walk α ⟨e, ta[0]!, e', ta'[0]!⟩
    return (l, mkAppN (c ``J.call) #[α, ← rel α l, e, ta[0]!, e', ta'[0]!, h])
  if e.isLet then return ← walk α (q.map fun x => x.letBody!.instantiate1 x.letValue!)
  if e.isAppOfArity ``Bind.bind 6 then return ← bind α q
  if e.isAppOfArity ``Result.ok 2 || e.isAppOfArity ``lift 2 then
    let (l, h) ← pureRel a[1]! a'[1]!
    return (l, mkAppN (c (if e.isAppOf ``lift then ``J.lift else ``J.ok)) #[α, ← rel α l, a[1]!, a'[1]!, t, t', ← eqTr t t', h])
  if e.isAppOfArity ``Result.fail 2 then return (.bot, mkAppN (c ``J.fail) #[α, a[1]!, t, e', t'])
  if e.isAppOfArity ``ite 5 then
    let h ← needEq "the branch" a[1]! a'[1]!
    let qa : Q := ⟨a[3]!, ta[3]!, a'[3]!, ta'[3]!⟩; let qb : Q := ⟨a[4]!, ta[4]!, a'[4]!, ta'[4]!⟩
    let (la, ha) ← walk α qa; let (lb, hb) ← walk α qb
    let l ← join α la lb
    return (l, mkAppN (c ``J.ite) #[α, ← rel α l, a[1]!, a'[1]!, a[2]!, a'[2]!, a[3]!, a[4]!, a'[3]!, a'[4]!,
      ta[3]!, ta[4]!, ta'[3]!, ta'[4]!, h, ← weaken α la l qa ha, ← weaken α lb l qb hb])
  if e.isAppOfArity ``loop 4 then return ← loop' α q
  if let some m ← matchMatcherApp? e then return ← matcher α q m
  let .const f _ := e.getAppFn | throwError "walk: {e}"
  if (← getEnv).contains (primOf f) || (← (isFree e).run {}) then return ← library α q f
  if let (some (i, f, xs), some (i', f', xs')) := (← method? e, ← method? e') then
    if i.isAppOf ``Pair.left then return ← hashCall i.appArg! f.getAppFn.constName! xs xs'
    if i.isApp && i.appArg!.isFVar && (← isProjectionFn i.getAppFn.constName!) then
      if (← getEnv).contains (i.getAppFn.constName!.getPrefix ++ .mkSimple f.getAppFn.constName!.getString!) then
        return ← hashCall i.appArg! f.getAppFn.constName! xs xs'
      return (.pub, mkAppN (c ``J.castR) #[α, ← rel α .pub, e, t, e, t, e', t',
        ← needEq "the call" e e', ← needEq "the call" t t', mkApp3 (c ``J.refl) α e t])
    return ← walk α ⟨← resolve i f xs, t, ← resolve i' f' xs', t'⟩
  call α q f

partial def bind (β : Expr) (q : Q) : M (Lab × Expr) := do
  let a := q.e.getAppArgs; let a' := q.e'.getAppArgs; let ta := q.t.getAppArgs; let ta' := q.t'.getAppArgs
  let α := a[2]!; let m := a[4]!; let m' := a'[4]!
  let k : Q := ⟨a[5]!, ta[3]!, a'[5]!, ta'[3]!⟩
  let ks := #[k.e, k.e', k.t, k.t']
  if m.isAppOfArity ``lift 2 && m.appArg!.isAppOf ``Aeneas.Std.Array.to_slice && ta[1]! == ta'[1]! then
    let (S, h) ← walk β (k.app m.appArg! m'.appArg!)
    return (S, mkAppN (mkConst ``J.bindLift) (#[α, β, ← rel β S, m.appArg!, m'.appArg!, ta[1]!, ta'[1]!] ++ ks ++ #[← mkEqRefl ta[1]!, h]))
  let qm : Q := ⟨m, ta[1]!, m', ta'[1]!⟩
  if m.isAppOf ``sylvanite_ct.public_slice && m != m' then
    let x := m.appArg!; let y := m'.appArg!
    let t := ta[1]!
    unless t.isAppOf (primOf ``sylvanite_ct.public_slice) do throwError "public_slice {t}"
    let j := mkAppN (mkConst ``NI.sylvanite_ct.public_slice) #[t.getAppArgs[0]!, t.getAppArgs[1]!, x, y]
    let eq ← mkEq x y
    let (S, h) ← withVars #[α, α, eq] fun v => do
      let env ← learn x y .pub v[2]!
      let (S, h) ← withReader (fun _ => env) (walk β (k.app v[0]! v[1]!))
      return (S, ← mkLambdaFVars v h)
    let R := mkLambda `a .default α (mkLambda `b .default α eq)
    return (S, mkAppN (mkConst ``J.bind) (#[α, β, R, ← rel β S] ++ qm.arr ++ ks ++ #[j, h]))
  let (l0, j) ← walk α qm
  let l ← norm α l0
  let j ← weaken α l0 l qm j
  if l == .pub then
    let (S, h) ← withLocalDeclD `a α fun x => do
      let (S, h) ← walk β (k.app x x); return (S, ← mkLambdaFVars #[x] h)
    return (S, mkAppN (mkConst ``J.bindEq) (#[α, β, ← rel β S] ++ qm.arr ++ ks ++ #[j, h]))
  let (S, h) ← intro α l (fun S x y => mkJ β S (k.app x y)) fun x y => walk β (k.app x y)
  return (S, mkAppN (mkConst ``J.bind) (#[α, β, ← rel α l, ← rel β S] ++ qm.arr ++ ks ++ #[j, h]))

partial def loop' (β : Expr) (q : Q) : M (Lab × Expr) := do
  let a := q.e.getAppArgs; let a' := q.e'.getAppArgs
  let α := a[0]!; let x := a[3]!; let x' := a'[3]!
  let b : Q := ⟨a[2]!, q.t.getAppArgs[3]!, a'[2]!, q.t'.getAppArgs[3]!⟩
  let cf := mkApp2 (mkConst ``ControlFlow [0, 0]) α β
  let (l0, h0) ← pureRel x x'
  let mut I ← norm α l0
  repeat
    let next ← IO.mkRef I
    let I0 := I
    let (S, h) ← intro α I0 (fun S y y' => mkJ cf S (b.app y y')) fun y y' => do
      let (l, h) ← walk cf (b.app y y')
      let .data [[c], [d]] ← expand cf l | throwError "LEAK: the loop exit is secret"
      let I' ← join α I0 c
      next.set I'
      let S := Lab.data [[I'], [← norm β d]]
      return (S, ← weaken cf l S (b.app y y') h)
    I ← next.get
    if I == I0 then
      let .data [_, [d]] := S | unreachable!
      return (d, mkAppN (mkConst ``J.loop) #[α, β, ← rel α I, ← rel β d, b.e, b.e', b.t, b.t', x, x', h, ← coerce α l0 I x x' h0])
  unreachable!

partial def matcher (α : Expr) (q : Q) (m : MatcherApp) : M (Lab × Expr) := do
  let #[d] := m.discrs | throwError "match on several values"
  let some m' ← matchMatcherApp? q.e' | throwError "matcher"
  let d' := m'.discrs[0]!
  let at' (x y : Expr) : MetaM Q := return ⟨← reduce q.e x, ← reduce q.t x, ← reduce q.e' y, ← reduce q.t' y⟩
  if m.alts.size == 1 then return ← walk α (← at' (← eta d) (← eta d'))
  if (← ctor? d).isSome && (← ctor? d').isSome then return ← walk α (← at' d d')
  let ty ← inferType d
  let .ind _ ls ps ts _ ← shape ty | throwError "match on {d}"
  let mk (i : Nat) (xs : Array Expr) := mkAppN (mkAppN (mkConst ts[i]!.1 ls) ps) xs
  let un (x y : Expr) : MetaM Q := return ⟨← setDiscr q.e x, ← setDiscr q.t x, ← setDiscr q.e' y, ← setDiscr q.t' y⟩
  if d == d' then
    let rs ← ts.mapIdxM fun i t => withVars t.2 fun xs => do
      let (l, h) ← walk α (← at' (mk i xs) (mk i xs)); return (l, ← mkLambdaFVars xs h)
    let S ← rs.foldlM (fun s r => join α s r.1) .bot
    let motive ← withLocalDeclD `z ty fun z => do mkLambdaFVars #[z] (← mkJ α S (← un z z))
    return (S, ← cases ty 0 motive d fun i xs x => do weaken α rs[i]!.1 S (← un x x) (mkAppN rs[i]!.2 xs))
  let (l0, h0) ← pureRel d d'
  let .data cs ← expand ty l0 | throwError "LEAK: match on the secret {d}"
  let h0 ← coerce ty l0 (.data cs) d d' h0
  let R ← rel ty (.data cs)
  let rs ← ts.mapIdxM fun i t => withVars t.2 fun xs => withVars t.2 fun ys =>
    withLocalDeclD `h (mkApp2 R (mk i xs) (mk i ys)) fun h => do
      let cp ← comps ty cs i xs ys
      if let some j := (cs[i]!).idxOf? .bot then
        return (Lab.bot, ← mkLambdaFVars (xs ++ ys ++ #[h]) (mkApp2 (mkConst ``False.elim [0])
          (← mkJ α .bot (← un (mk i xs) (mk i ys))) (conjGet cp j h)))
      let env := (List.range xs.size).foldl (fun (env : Env) j => env.insert xs[j]! (ys[j]!, (cs[i]!)[j]!, conjGet cp j h)) (← read)
      let (l, p) ← withReader (fun _ => env) do walk α (← at' (mk i xs) (mk i ys))
      return (l, ← mkLambdaFVars (xs ++ ys ++ #[h]) p)
  let S ← rs.foldlM (fun s r => join α s r.1) .bot
  let P ← withVars #[ty, ty] fun z => do mkLambdaFVars z (← mkJ α S (← un z[0]! z[1]!))
  let p ← elimRel ty cs P fun i xs ys h => do
    weaken α rs[i]!.1 S (← un (mk i xs) (mk i ys)) (mkAppN rs[i]!.2 (xs ++ ys ++ #[h]))
  return (S, mkApp3 p d d' h0)

partial def library (α : Expr) (q : Q) (f : Name) : M (Lab × Expr) := do
  if let .ok h ← eqOf q.e q.e' then
    unless borrow α do
      if let .ok h' ← eqOf q.t q.t' then
        return (.pub, mkAppN (mkConst ``J.castR) #[α, ← rel α .pub, q.e, q.t, q.e, q.t, q.e', q.t', h, h', mkApp3 (mkConst ``J.refl) α q.e q.t])
  for lem in ← lemmas `NI f do
    let (xs, c) ← openLemma lem
    let ca := c.getAppArgs
    let isJ := c.isAppOf ``J
    if ← withReducible (isDefEq ca[2]! q.e <&&> isDefEq ca[if isJ then 4 else 3]! q.e' <&&>
        (if isJ then isDefEq ca[3]! q.t <&&> isDefEq ca[5]! q.t' else pure true)) then
      let pat ← parse ((xs.find? (·.1 == `R)).map (·.2)) (← instantiateMVars ca[1]!)
      let env ← read
      let hl ← discharge xs fun T l ty => do
        let j := ty.bindingBody!.bindingBody!.bindingBody!
        let k (x y : Expr) : Q := let a := (j.instantiateRev #[x, y, x]).getAppArgs; ⟨a[2]!, a[3]!, a[4]!, a[5]!⟩
        let (_, h) ← intro T l (fun S x y => mkJ T S (k x y)) (fun x y => do
          let (l', h) ← walk T (k x y); return (l, ← weaken T l' l (k x y) h)) env
        return h
      let l := hl.fill pat
      let h ← instantiateMVars (mkAppN (mkConst lem) (xs.map (·.2)))
      if isJ then return (l, h)
      return (l, mkAppN (mkConst ``J.ofV) (#[α, ← rel α l] ++ q.arr ++ #[← eqTr q.t q.t', h]))
  unless ← flat α do throwError "no rule for {q.e}"
  return (.top, mkAppN (mkConst ``J.top) #[α, q.t, q.t', q.e, q.e', ← eqTr q.t q.t'])

/-- A call of the hash layer of a pair. -/
partial def hashCall (p : Expr) (f : Name) (xs ys : Array Expr) : M (Lab × Expr) := do
  let mut h := mkApp (mkConst ((← inferType p).constName! ++ .mkSimple f.getString!)) p
  for x in xs, y in ys do h := mkApp2 h x y
  repeat
    let ty ← inferType h
    unless ty.isForall do return (← parse none ty.getAppArgs[1]!, h)
    let d := ty.bindingDomain!
    let x := d.appFn!.appArg!; let y := d.appArg!
    let (l, r) ← pureRel x y
    h := mkApp h (← coerce (← inferType x) l (← parse none d.appFn!.appFn!) x y r)
  unreachable!

partial def call (α : Expr) (q : Q) (f : Name) : M (Lab × Expr) := do
  for d in ← getLCtx do
    if d.type.isAppOfArity ``J 6 && d.type.getAppArgs[2:].toArray == q.arr then
      return (← parse none d.type.getAppArgs[1]!, d.toExpr)
  let ts := q.t.getAppArgs; let ts' := q.t'.getAppArgs
  unless q.t.isAppOf (trOf f) do throwError "call {q.e} with trace {q.t}"
  let info ← getFunInfo (mkConst (trOf f))
  -- 0: data, 1: fixed, 2: dictionary
  let mut kind := #[]
  let res := (← getFunInfo (mkConst f)).resultDeps
  for x in ts, p in info.paramInfo do
    let k ← if kind.size > 0 && kind.back! == 1 && !(← methods ts[kind.size - 1]!).isEmpty then pure 2
      else if p.hasFwdDeps || res.contains (kind.filter (· != 2)).size || (← inferType x).isSort || !(← methods x).isEmpty then pure 1 else pure 0
    kind := kind.push k
  let plainArgs (xs : Array Expr) := (xs.zip kind).filterMap fun (x, k) => if k == 2 then none else some x
  let mk (xs ys : Array Expr) : Q := ⟨mkAppN (mkConst f) (plainArgs xs), mkAppN (mkConst (trOf f)) xs,
    mkAppN (mkConst f) (plainArgs ys), mkAppN (mkConst (trOf f)) ys⟩
  let mut fixed := #[]; let mut labs := #[]; let mut args := #[]; let mut mid := #[]; let mut eqs := #[]
  for x in ts, y in ts', k in kind do
    if k != 0 then
      fixed := fixed.push (x, y); mid := mid.push y; continue
    let ty ← inferType x
    let (l0, h) ← pureRel x y
    let l ← norm ty l0
    let h ← coerce ty l0 l x y h
    labs := labs.push l
    if l == .pub then
      args := args.push x; mid := mid.push x
      if x != y then eqs := eqs.push (mid.size - 1, ← mkExpectedTypeHint h (← mkEq x y))
    else args := args ++ #[x, y, h]; mid := mid.push y
  let (S, h) ← if labs.all (· == .pub) && f.getPrefix == `sylvanite_core.keccak && (← mentions q.e) then do
      pure (Lab.top, ← weaken α .pub .top ⟨q.e, q.t, q.e, q.t⟩ (mkApp3 (mkConst ``J.refl) α q.e q.t))
    else if labs.all (· == .pub) && fixed.all (fun x => x.1 == x.2) && !(← mentions q.e) then
      pure (Lab.pub, mkApp3 (mkConst ``J.refl) α q.e q.t) else do
    let gs := (fixed.foldl (fun s x => collectFVars (collectFVars s x.1) x.2) {}).fvarIds.map mkFVar
    for g in gs do unless (← inferType g).isConst do throwError "fixed argument {g}"
    let (nm, S) ← context f kind gs fixed labs mk
    pure (S, mkAppN (mkConst nm) (gs ++ args))
  if eqs.isEmpty then return (S, h)
  let m := mk ts mid
  withVars (← eqs.mapM fun x => inferType ts[x.1]!) fun zs => do
    let z := mk ts ((eqs.zip zs).foldl (fun xs (x, z) => xs.set! x.1 z) mid)
    let h1 ← congrN (← mkLambdaFVars zs z.e') (eqs.map (·.2))
    let h2 ← congrN (← mkLambdaFVars zs z.t') (eqs.map (·.2))
    return (S, mkAppN (mkConst ``J.castR) #[α, ← rel α S, q.e, q.t, m.e', m.t', q.e', q.t', h1, h2, h])

/-- The theorem for f under the given labels. -/
partial def context (f : Name) (kind : Array Nat) (gs : Array Expr) (fixed : Array (Expr × Expr)) (labs : Array Lab)
    (mk : Array Expr → Array Expr → Q) : MetaM (Name × Lab) := do
  let key := (f, fixed.map (fun x => (x.1.abstract gs, x.2.abstract gs)), labs)
  if let some r := (← memo.get).thms[key]? then return r
  let ci ← getConstInfo f; let ti ← getConstInfo (trOf f)
  let rec go (ty : Expr) (i : Nat) (fx : List (Expr × Expr)) (ls : List Lab) (xs ys vs : Array Expr) : M (Lab × Expr × Expr) := do
    if i == kind.size then
      let q := mk xs ys
      let α := (← inferType q.e).appArg!
      let u : Q := ⟨ci.value!.beta q.e.getAppArgs, ti.value!.beta xs, ci.value!.beta q.e'.getAppArgs, ti.value!.beta ys⟩
      let (l0, h) ← walk α u
      let l ← norm α l0
      return (l, ← mkForallFVars vs (← mkJ α l q), ← mkLambdaFVars vs (← weaken α l0 l q h))
    let d := ty.bindingDomain!; let n := ty.bindingName!
    if kind[i]! != 0 then
      return ← go (ty.bindingBody!.instantiate1 fx.head!.1) (i + 1) fx.tail ls (xs.push fx.head!.1) (ys.push fx.head!.2) vs
    withLocalDeclD n d fun x => do
      let next := go (ty.bindingBody!.instantiate1 x) (i + 1) fx ls.tail
      if ls.head! == .pub then return ← next (xs.push x) (ys.push x) (vs.push x)
      withLocalDeclD (n.appendAfter "'") d fun y => do
        withLocalDeclD `h (mkApp2 (← rel d ls.head!) x y) fun h =>
          withReader (·.insert x (y, ls.head!, h)) (next (xs.push x) (ys.push y) (vs ++ #[x, y, h]))
  let lctx ← gs.foldlM (fun (l : LocalContext) g => return l.addDecl (← g.fvarId!.getDecl)) {}
  let (l, ty, v) ← try withLCtx lctx {} (go ti.type 0 fixed.toList labs.toList #[] #[] gs {})
    catch ex => throwError "in {f} {" ".intercalate (labs.toList.map Lab.str)}:\n{ex.toMessageData}"
  let nm ← fresh `ni
  addDecl <| .thmDecl { toConstantVal := ⟨nm, [], ty⟩, value := ← instantiateMVars v }
  memo.modify (Memo.add · (.thm key (nm, l)))
  return (nm, l)
end

/-- Reads a hypothesis into the environment. -/
partial def hyp (h ty : Expr) : M Env := do
  let ty := ty.headBeta
  if let some (a, b) := ty.and? then
    let env ← hyp (mkApp3 (mkConst ``And.left) a b h) a
    return ← hyp (mkApp3 (mkConst ``And.right) a b h) b env
  if let some (_, a, b) := ty.eq? then
    let red (a : Expr) : MetaM Expr := do
      let a := head a
      let some m ← matchMatcherApp? a | return a
      if m.alts.size > 1 && (← ctor? m.discrs[0]!).isNone then return a
      return head (← reduce a (← eta m.discrs[0]!))
    let a ← red a; let b ← red b
    -- A view of an enum: one summand for each constructor.
    if let (some m, some m') := (← matchMatcherApp? a, ← matchMatcherApp? b) then
      let x := m.discrs[0]!; let y := m'.discrs[0]!
      let ty ← inferType x
      let .ind _ ls ps ts _ ← shape ty | throwError "view {a}"
      let mk (i : Nat) (xs : Array Expr) := mkAppN (mkAppN (mkConst ts[i]!.1 ls) ps) xs
      let eq (u v : Expr) : MetaM Expr := do mkEq (← setDiscr a u) (← setDiscr a v)
      let rs ← ts.mapIdxM fun i t => withVars t.2 fun xs => withVars t.2 fun ys => do
        withLocalDeclD `h (← eq (mk i xs) (mk i ys)) fun e => do
          let env ← hyp e (← inferType e)
          let r ← (xs.zip ys).mapM fun (u, v) => pureRel u v env
          return (r.toList.map (·.1), ← r.mapM fun p => mkLambdaFVars (xs ++ ys ++ #[e]) p.2)
      let cs := rs.toList.map (·.1)
      let R ← rel ty (.data cs)
      let rec clash (u v e : Expr) : MetaM Expr := do
        let e ← mkExpectedTypeHint e (← mkEq u v)
        let (some (k, xs), some (k', ys)) := (← ctor? u, ← ctor? v) | throwError "view {a}"
        if k.name != k'.name then return ← mkNoConfusion (mkConst ``False) e
        if xs.isEmpty then throwError "view {a}"
        let h ← mkAppM (k.name ++ `inj) #[e]
        let cp ← (xs.zip ys).mapM fun (x, y) => mkEq x y
        (List.range xs.size).firstM fun i => clash xs[i]! ys[i]! (conjGet cp i h)
      let p ← withVars #[ty, ty] fun z => do
        let goal (u v : Expr) : MetaM Expr := do mkArrow (← eq u v) (mkApp2 R u v)
        let c ← cases ty 0 (← mkLambdaFVars #[z[0]!] (← goal z[0]! z[1]!)) z[0]! fun i xs u => do
          cases ty 0 (← mkLambdaFVars #[z[1]!] (← goal u z[1]!)) z[1]! fun j ys v => do
            withLocalDeclD `h (← eq u v) fun e => do
              mkLambdaFVars #[e] (← if i == j then do
                  pure (conjMk (← comps ty cs i xs ys) (rs[i]!.2.map (mkAppN · (xs ++ ys ++ #[e]))))
                else clash (← reduce a u) (← reduce a v) e)
        mkLambdaFVars z c
      return ← learn x y (.data cs) (mkApp3 p x y h)
    if a == b then return ← read
    if let (some (k, _), some (k', _)) := (← ctor? a, ← ctor? b) then
      if k.name == k'.name then
        let h ← mkAppM (k.name ++ `inj) #[← mkExpectedTypeHint h (← mkEq a b)]
        return ← hyp h (← inferType h)
    if a.isAppOf ``UScalar.val && b.isAppOf ``UScalar.val then
      return ← learn a.appArg! b.appArg! .pub (← mkAppM ``UScalar.eq_of_val_eq #[← mkExpectedTypeHint h (← mkEq a b)])
    if a.isAppOfArity ``Prod.mk 4 && b.isAppOfArity ``Prod.mk 4 then
      let h ← mkAppM ``Prod.mk.inj #[← mkExpectedTypeHint h (← mkEq a b)]
      return ← hyp h (← inferType h)
    if let .const n _ := a.getAppFn then
      if [``lenS, ``lenV, ``lens, ``lens₃].contains n then
        let h ← mkAppM (n ++ `rel) #[← mkExpectedTypeHint h (← mkEq a b)]
        return ← hyp h (← inferType h)
      if [``mapV, ``mapS, ``Option.map].contains n then
        let #[α, _, f, x] := a.getAppArgs | throwError "view {a}"
        let (l, k) ← withVars #[α, α] fun z => do
          withLocalDeclD `h (← mkEq (mkApp f z[0]!) (mkApp f z[1]!)) fun e => do
            let (l, p) ← pureRel z[0]! z[1]! (← hyp e (← inferType e))
            return (l, ← mkLambdaFVars (z.push e) p)
        let p ← mkAppOptM ((if n == ``Option.map then `Sylvanite.Leak.mapO else n) ++ `rel)
          #[α, ← rel α l, none, f, x, b.appArg!, k, ← mkExpectedTypeHint h (← mkEq a b)]
        return ← learn x b.appArg! (if n == ``Option.map then .data [[], [l]] else .seq l) p
      if (`Sylvanite.Leak).isPrefixOf n && (← isProjectionFn n) then return ← learn a.appArg! b.appArg! (.opq n) h
      if (`Sylvanite.Leak).isPrefixOf n then
        return ← hyp h (← mkEq (← unfoldDefinition a) (← unfoldDefinition b))
    return ← learn a b .pub h
  if [``Eq, ``RVec, ``RSlice, ``RArr].any ty.isAppOf then
    return ← learn ty.appFn!.appArg! ty.appArg! (← parse none ty.appFn!.appFn!) h
  if let some ty' ← unfoldDefinition? ty then hyp h ty' else read

partial def prove (ty : Expr) : MetaM Expr := forallTelescope ty fun xs g => do
    if g.isAppOf ``LeaksOnly then
      let #[X, V, α, view, f, t] := g.getAppArgs | unreachable!
      let c := mkAppN (mkConst ``LeaksOnly.of) #[α, X, V, view, f, t]
      return ← mkLambdaFVars xs (mkApp c (← prove (← inferType c).bindingDomain!))
    let mut env : Env := {}
    for x in xs do
      if ← isProof x then env ← hyp x (← inferType x) env
    let a := g.getAppArgs
    let α := a[0]!
    let j := g.isAppOf ``J
    let o := if j then 2 else 1
    let q : Q := ⟨a[o]!, a[o + 1]!, a[o + 2]!, a[o + 3]!⟩
    let q ← q.arr.mapM fun e => Meta.transform e (pre := fun e => do
      let .const n _ := e.getAppFn | return .continue
      if ((`Sylvanite.Leak.Of).isPrefixOf n && n.getString! == "tr") && !(← forallTelescope (← getConstInfo n).type fun _ b => return b == trace) then
        return .visit (← unfoldDefinition e).headBeta
      return .continue)
    let q : Q := ⟨q[0]!, q[1]!, q[2]!, q[3]!⟩
    let (l, h) ← walk α q env
    mkLambdaFVars xs (← if j then do weaken α l (← parse none a[1]!) q h
      else do pure (mkAppN (mkConst ``J.sameTrace) (#[α, ← rel α l] ++ q.arr ++ #[h])))

elab "leak_theorem " n:ident " : " t:term : command => liftTermElabM do
  let ty ← instantiateMVars (← Term.elabTermAndSynthesize t (mkSort 0))
  if ty.hasSorry then throwAbortCommand
  let v ← prove ty
  addDecl <| .thmDecl { toConstantVal := ⟨(← getCurrNamespace) ++ n.getId, [], ty⟩, value := ← instantiateMVars v }

end Sylvanite.Leak.Check
