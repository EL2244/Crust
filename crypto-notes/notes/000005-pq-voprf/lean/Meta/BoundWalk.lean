import Meta.BoundCost
/-! Untrusted. `bound_theorem` infers and proves bounds for a function and all that it calls. -/
open Lean Meta Elab Command Aeneas.Std

namespace Sylvanite.Leak.Bound.An
open Instrument

def dead (α e t : Expr) (tl : Tail) (h : MetaM Expr) : M Res := do
  let P ← match tl with | .check P _ => pure P | _ => pred α .bot
  let z : CM := {}
  return ⟨α, e, t, P, .abs .bot, ← rule ``B.dead #[α, P, e, t, ← if (← read).dry then pure dummy else h], z, z.expr, true⟩

def leavesOf (ty x : Expr) (a : Abs) : MetaM (Array (Expr × Expr × Num)) := do
  let r ← IO.mkRef #[]
  discard <| mapLeaves (m := MetaM) ty x a true fun ty t n => do r.modify (·.push (ty, t, n)); return n
  r.get
def setLeaves (ty x : Expr) (a : Abs) (ns : Array Num) : MetaM Abs := do
  let i ← IO.mkRef 0
  mapLeaves (m := MetaM) ty x a true fun _ _ _ => do let j ← i.modifyGet fun j => (j, j + 1); return ns[j]!
partial def widen (old new : Abs) : Abs :=
  match old, new with
  | .num a, .num b => if a == b then new else .top
  | .seq a x, .seq b y => .seq ⟨if b.lo < a.lo then 0 else b.lo, if b.hi > a.hi then big else b.hi, none, none⟩ (widen x y)
  | .data x, .data y => .data ((x.zip y).map fun | (some x, some y) => some ((x.zip y).map fun (x, y) => widen x y) | (_, y) => y)
  | _, _ => new

structure Exit where
  (new old : Array Num) (abs : Abs) (up down : Array Bool)
structure Plan where
  (inv : Abs) (self : Array Bool) (extras : Array Expr := #[]) (sub : List (Expr × Num) := [])
  (lower : List (Expr × Expr × Lin × Int × Int) := []) (μ : Expr := default)
  deriving BEq

mutual
partial def walk (α e t : Expr) (tl : Tail) : M Res := do
  let e ← head e; let t ← head t
  let ta := t.getAppArgs; let a := e.getAppArgs
  let wrap (n : Name) (pre : Array Expr) (mid : Res → Array Expr) (c : CM) (ce : Expr) (u : Expr) : M Res := do
    let r ← (← walk α e u tl).ifOpen
    Res.ifOpen { r with t, cm := c.add r.cm, ce := cAdd ce r.ce, lit := false, pf := ← rule n (#[α, r.P] ++ pre ++ mid r) }
  if t.isAppOf ``Tr.pre then
    let (c, ce, w) ← wOf ta[0]!
    return ← wrap ``B.pre #[ta[0]!, e, ta[1]!, ce] (fun r => #[r.ce, w, r.pf]) c ce ta[1]!
  if t.isAppOf ``Tr.arm then return ← wrap ``B.arm #[ta[0]!, e, ta[1]!] (fun r => #[r.ce, r.pf]) (.steps 1) (c0 ``one) ta[1]!
  if t.isAppOf ``Tr.call then return ← wrap ``B.call #[e, ta[0]!] (fun r => #[r.ce, r.pf]) (.steps 2) (CM.steps 2).expr ta[0]!
  if e.isLet then return ← walk α (e.letBody!.instantiate1 e.letValue!) (t.letBody!.instantiate1 t.letValue!) tl
  if e.isAppOfArity ``Bind.bind 6 then return ← bind α e t tl
  let tl' ← match tl with | .free => Tail.synth <$> scope | _ => pure tl
  if e.isAppOfArity ``lift 2 && (a[1]!.isAppOf ``alloc.vec.Vec.deref_mut || a[1]!.isAppOf ``Aeneas.Std.Array.to_slice_mut) then
    return ← (← library α e t `lift).finish tl
  if e.isAppOfArity ``Result.ok 2 || e.isAppOfArity ``lift 2 then
    let x ← canon a[1]!
    let v ← absOf x
    let (c, ce, w) ← wOf t
    let n := if e.isAppOf ``lift then ``B.lift else ``B.ok
    if let .free := tl then
      if v.abs != .top && e.isAppOf ``lift then
        let P ← withLocalDeclD `r α fun r => do mkLambdaFVars #[r] (← mkEq r x)
        return ⟨α, e, t, P, .raw none, ← rule n #[α, P, a[1]!, t, ce, ← mkEqRefl x, w], c, ce, false⟩
    let (P, out, h) ← match tl' with
      | .check P k => do pure (P, Out.abs .top, ← k x v)
      | .synth k => do let b ← norm α (← elim α v.abs k); pure (← pred α b, .abs b, ← coerce α x v b)
      | .free => unreachable!
    return ⟨α, e, t, P, out, ← rule n #[α, P, a[1]!, t, ce, h, w], c, ce, false⟩
  if e.isAppOfArity ``Result.fail 2 then
    let r ← dead α e t tl (pure dummy)
    return { r with pf := ← rule ``B.fail #[α, r.P, a[1]!, t] }
  if e.isAppOfArity ``ite 5 then
    let p := a[1]!
    let side (pos : Bool) : M Res := withLocalDeclD `g (if pos then p else mkNot p) fun g => do
      let i := if pos then 3 else 4
      let r ← match ← refute p pos g with
        | some h => dead α a[i]! ta[i]! tl' h
        | none => do (← walk α a[i]! ta[i]! tl' (← assume p pos g)).ifOpen
      return { r with pf := ← mkLambdaFVars #[g] r.pf }
    let ra ← side true; let rb ← side false
    let j ← join α ra.getAbs rb.getAbs
    let c := ra.cm.max rb.cm
    let fix (r : Res) (q : Expr) : M Res := withLocalDeclD `g q fun g => do
      let r := { r with pf := r.pf.beta #[g] }
      let r ← if tl' matches .check .. then pure r else r.weaken j
      let r ← if c.closed then pure r else r.toCost c
      return { r with pf := ← mkLambdaFVars #[g] r.pf }
    let ra ← fix ra p; let rb ← fix rb (mkNot p)
    return ← Res.ifOpen ⟨α, e, t, ra.P, .abs j, ← rule ``B.ite #[α, ra.P, p, a[2]!, a[3]!, a[4]!, ta[3]!, ta[4]!, ra.ce, rb.ce, ra.pf, rb.pf],
      c, mkApp2 (c0 ``Cost.max) ra.ce rb.ce, false⟩
  if e.isAppOfArity ``loop 4 then return ← (← loop' α e t).finish tl
  if let some m ← matchMatcherApp? e then return ← matcher α e t m tl tl'
  let .const f _ := e.getAppFn | throwError "walk: {e}"
  if (← getEnv).contains (primOf f) || (← (isFree e).run {}) then return ← (← library α e t f).finish tl
  if let some (i, g, xs) ← method? e then
    if let (true, some hb) := (i.isFVar, (← glob.get).hb) then
      let h := mkAppN (mkAppN (c0 (``HB ++ Name.mkSimple g.getAppFn.constName!.getString!)) ((← inferType hb).getAppArgs.push hb)) xs
      return ← (← useB α e t h none).finish tl
    return ← walk α (← resolve i g xs) t tl
  if (← inlined.get).contains (f.getPrefix.str (f.getString!.dropEnd 5).toString) && f.getString!.endsWith "_loop" || (← opened.get).contains f then
    return { (← walk α (← unfoldDefinition e) (← unfoldDefinition t) tl) with m := e, t }
  (← call α e t f).finish tl

/-- A proof of B whose cost is a term in the arguments. -/
partial def useB (α e t h : Expr) (R : Option (Expr × Abs)) : M Res := do
  let ty := (← instantiateMVars (← inferType h)).headBeta.getAppArgs
  let us ← (parts ty[5]!).mapM upper
  let c := CM.of (us.map (·.1))
  let gs := ((parts ty[5]!).zip us).map fun (x, u) => mkNatLE x u.1.expr
  return ⟨α, e, t, ty[4]!, .raw R, ← rule ``B.cost #[α, ty[4]!, e, t, ty[5]!, c.expr, h, conjMk gs (us.map (·.2))], c, c.expr, true⟩

partial def bind (β e t : Expr) (tl : Tail) : M Res := do
  let a := e.getAppArgs; let ta := t.getAppArgs
  let α := a[2]!; let m := a[4]!
  let tl ← match tl with | .free => Tail.synth <$> scope | _ => pure tl
  if m.isAppOfArity ``lift 2 && m.appArg!.isAppOf ``Aeneas.Std.Array.to_slice then
    let (c, ce, w) ← wOf ta[1]!
    let r ← (← walk β (mkApp a[5]! m.appArg!) (mkApp ta[3]! m.appArg!) tl).ifOpen
    return ← Res.ifOpen { r with m := e, t, cm := c.add r.cm, ce := cAdd ce r.ce, lit := false, pf := ← rule ``B.bindLift #[α, β, r.P, m.appArg!, ta[1]!, ce, r.ce, a[5]!, ta[3]!, w, r.pf] }
  let r1 ← (← walk α m ta[1]! .free).ifOpen
  let r2 ← under r1 fun x h v => do
    let r ← if v.abs == .bot then dead β (mkApp a[5]! x) (mkApp ta[3]! x) tl v.pf
      else walk β (mkApp a[5]! x) (mkApp ta[3]! x) tl
    let r ← if r.cm.closed && r1.cm.closed then pure r else r.settle
    return { r with pf := ← mkLambdaFVars #[x, h] r.pf }
  let r1 ← if r2.cm.closed then pure r1 else r1.settle
  Res.ifOpen { r2 with m := e, t, cm := r1.cm.add r2.cm, ce := cAdd r1.ce r2.ce, lit := false, pf := ← rule ``B.bind #[α, β, r1.P, r2.P, m, ta[1]!, r1.ce, r2.ce, a[5]!, ta[3]!, r1.pf, r2.pf] }

partial def matcher (α e t : Expr) (m : MatcherApp) (tl tl' : Tail) : M Res := do
  let #[d] := m.discrs | throwError "match on several values"
  let back (r : Res) : Res := { r with m := e, t }
  if m.alts.size == 1 then let d ← eta d; return back (← walk α (← reduce e d) (← reduce t d) tl)
  if (lit? d).isSome then return back (← walk α (← withTransparency .all (reduce e d)) (← withTransparency .all (reduce t d)) tl)
  if let .num k 255 ← shape (← inferType d) then
    let dc ← canon d
    let (n, fs) ← evalNat (← leaf (← inferType d) dc)
    unless n.isConst do throwError "match on {d}"
    let mk := mkApp (c0 ``U8.ofNat) (mkNatLit n.lo)
    let l := mkApp mk (← mkDecideProof (← whnfR (← inferType mk).bindingDomain!.cleanupAnnotations))
    let r ← walk α (← setDiscr e l) (← setDiscr t l) tl
    if (← read).dry then return back r
    let h := mkApp4 (c0 ``UScalar.eq_of_val_eq) k l d (← mkEqSymm (← prove (mkNatEq (← leaf (← inferType d) dc) (mkNatLit n.lo)) (← fs)))
    let motive ← withLocalDeclD `z (← inferType d) fun z => do mkLambdaFVars #[z] (← mkB α (← setDiscr e z) (← setDiscr t z) r.P r.ce)
    return back { r with pf := mkAppN (mkConst ``Eq.ndrec [0, 1]) #[← inferType d, l, motive, r.pf, d, h] }
  if (← ctor? d).isSome then return back (← walk α (← reduce e d) (← reduce t d) tl)
  let ty ← inferType d
  let .ind _ ls ps ts _ ← shape ty | throwError "match on {d}"
  let dc ← canon d
  if (← keep.get) && (← ctor? dc).isSome then return back (← walk α (← reduce e dc) (← reduce t dc) tl)
  let v ← absOf dc
  let va ← stripSelf ty dc v.abs
  let P ← pred ty va
  let mk (i : Nat) (xs : Array Expr) := mkAppN (mkAppN (mkConst ts[i]!.1 ls) ps) xs
  let rs ← ts.mapIdxM fun i c => withVars c.2 fun xs => withLocalDeclD `h (P.beta #[mk i xs]) fun h => do
    let e' ← reduce e (mk i xs); let t' ← reduce t (mk i xs)
    let vs ← fieldVals ty (mk i xs) ⟨va, pure h⟩ i xs
    let r ← if va == .bot || (match va with | .data cs => cs[i]!.isNone | _ => false) then dead α e' t' tl' (pure h) else do
      let ctx ← (xs.zip vs).foldlM (init := ← read) fun ctx (x, w) => do
        let t ← inferType x
        bindVal t x ⟨← selfify t x w.abs, w.pf⟩ ctx
      (← walk α e' t' tl' ctx).ifOpen
    return { r with m := ← mkLambdaFVars xs r.m, t := ← mkLambdaFVars xs r.t, pf := ← mkLambdaFVars (xs.push h) r.pf }
  let j ← rs.foldlM (fun j r => join α j r.getAbs) .bot
  let c := rs.foldl (fun c r => c.max r.cm) {}
  let Q ← match tl' with | .check Q _ => pure Q | _ => pred α j
  let motive ← withLocalDeclD `z ty fun z => do
    mkLambdaFVars #[z] (← mkArrow (P.beta #[z]) (← mkB α (← setDiscr e z) (← setDiscr t z) Q c.expr))
  let ctx ← read
  let p ← if ctx.dry then pure dummy else cases ty 0 motive d fun i xs y => withLocalDeclD `h (P.beta #[y]) fun h => do
    let r := rs[i]!
    let r := { r with m := r.m.beta xs, t := r.t.beta xs, pf := r.pf.beta (xs.push h) }
    let r ← if tl' matches .check .. then pure r else r.weaken j ctx
    mkLambdaFVars #[h] (← r.toCost c ctx).pf
  return ⟨α, e, t, Q, .abs j, mkApp p (← if ctx.dry then pure dummy else v.pf), c, c.expr, true⟩

partial def library (α e t : Expr) (f : Name) : M Res := do
  if f == ``core.result.Result.Insts.CoreOpsTry.branch then
    let a := e.getAppArgs
    let x ← canon a[2]!; let ty ← inferType x
    let v ← absOf x
    let va ← stripSelf ty x v.abs
    let .data [o, er] ← expand ty va | return ← dead α e t (.synth 0) v.pf
    let b ← norm α (.data [o, er.map fun _ => [.top]])
    let P ← pred α b; let Q ← pred ty va
    let side (T : Expr) (c : Name) (triv : Bool) : MetaM Expr := withLocalDeclD `v T fun y => do
      let z := mkApp3 (mkConst c (← normTy ty).getAppFn.constLevels!) a[0]! a[1]! y
      withLocalDeclD `h (← mkEq a[2]! z) fun h => do
        mkLambdaFVars #[y, h] (← if triv then pure dummy else do pure (mkAppN (mkConst ``Eq.ndrec [0, 1]) #[ty, a[2]!, Q, ← v.pf, z, h]))
    let pf ← if (← read).dry then pure dummy else do
      rule `Sylvanite.Leak.Bound.B.branch #[a[0]!, a[1]!, a[2]!, P, ← side a[0]! ``core.result.Result.Ok (b == .top || va == .top),
        ← side a[1]! ``core.result.Result.Err er.isSome]
    return ⟨α, e, t, P, .abs b, pf, .steps 1, c0 ``one, false⟩
  if f == ``core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual then
    let a := e.getAppArgs
    let b := Abs.data [none, some [.top]]
    let P ← pred α b
    return ⟨α, e, t, P, .abs b, ← rule ``B.ofV #[α, P, e, t, c0 ``one, mkAppN (c0 `Sylvanite.Leak.Bound.residual) a, ← rule ``W.op #[]],
      .steps 1, c0 ``one, false⟩
  for lem in ← lemmas `LB f do
    let (xs, c) ← openLemma lem
    let ca := c.getAppArgs
    let get (n : Name) := (xs.find? (·.1 == n)).map (·.2)
    discard <| isDefEq ca[0]! (← wt)
    unless ← withReducible (isDefEq ca[2]! e <&&> isDefEq ca[3]! t) do continue
    let hs := xs.filter (·.1 != `h')
    let (some (R, ra), fin) ← discharge hs | unreachable!
    fin
    let hc := (get `hc).get!
    let el ← instantiateMVars (get `α).get!
    let r ← withLocalDeclD `a el fun z => do withLocalDeclD `h (← predAt el ra z) fun h => do
      let b := ((← instantiateMVars (← inferType hc)).bindingBody!.bindingBody!.instantiateRev #[z, h]).getAppArgs
      let k := (← scope) - 2
      let r ← walk el b[2]! b[3]! (.synth k) (← bindVal el z ⟨ra, pure h⟩)
      let mut s := r.getAbs
      if let some h' := get `h' then
        let x ← canon (← instantiateMVars (← inferType h')).appArg!.appArg!
        s ← join el s (← elemOf (← inferType x) x (← absOf x)).1
      s ← if ← tracked el then norm el s else pure .top
      let r ← (← r.weaken s).settle
      return { r with pf := ← mkLambdaFVars #[z, h] r.pf }
    let _ := R
    (get `S).get!.mvarId!.assign r.P; (get `k).get!.mvarId!.assign r.ce; hc.mvarId!.assign r.pf
    if let some h' := get `h' then
      let x ← canon (← instantiateMVars (← inferType h')).appArg!.appArg!
      h'.mvarId!.assign (← if (← read).dry then pure dummy else do coerceAll (← inferType x) x (← absOf x) r.getAbs)
    let bound (h v : Name) : M Lin := do
      let some hm := get h | return {}
      let (l, p) ← upper (← instantiateMVars (← inferType hm)).appFn!.appArg!
      (get v).get!.mvarId!.assign l.expr; hm.mvarId!.assign p
      return l
    let m ← bound `hm `m; let z ← bound `hz `z
    let cm ← r.cm.smul m
    let cm := if (get `hz).isSome then CM.add { s := .const (if f == ``alloc.vec.from_elem || f == ``alloc.vec.Vec.resize then 2 else 1), a := z } cm else cm
    return ← Res.ifOpen ⟨α, e, t, ← instantiateMVars ca[4]!, .raw (some (r.P, r.getAbs)),
      ← instantiateMVars (mkAppN (c0 lem) (xs.map (·.2))), cm, ← instantiateMVars ca[5]!, false⟩
  let (c, ce, w) ← wOf t
  let useful ← match ← shape α with | .atom => pure false | _ => pure true
  if useful then
    for lem in ← lemmas `LV f do
      let (xs, g) ← openLemma lem
      unless ← withReducible (isDefEq g.getAppArgs[1]! e) do continue
      let (R, fin) ← discharge xs
      fin
      let P ← instantiateMVars g.appArg!
      return ⟨α, e, t, P, .raw R, ← rule ``B.ofV #[α, P, e, t, ce, ← instantiateMVars (mkAppN (c0 lem) (xs.map (·.2))), w], c, ce, false⟩
    if ← tracked α then logWarning m!"no rule for {e}"
  return ⟨α, e, t, mkLambda `x .default α (c0 ``True), .abs .top, ← rule ``B.any #[α, e, t, ce, w], c, ce, false⟩

partial def call (α e t : Expr) (f : Name) : M Res := do
  let ts := t.getAppArgs
  unless t.isAppOf (trOf f) do throwError "call {e} with trace {t}"
  let hintName := `Sylvanite.Leak.Bound.Hint ++ f
  if (← getEnv).contains hintName then
    let (xs, c) ← openLemma hintName
    let g ← glob.get
    if ← (isDefEq c.getAppArgs[0]! g.wt <&&> withReducible (isDefEq c.getAppArgs[2]! e <&&> isDefEq c.getAppArgs[3]! t)) then
      let mut ok := true
      let (R, fin) ← discharge xs
      fin
      for (n, m) in xs do
        if ← m.mvarId!.isAssigned then continue
        if n == `hb then m.mvarId!.assign g.hb.get!; continue
        let ty ← canon (← instantiateMVars (← inferType m))
        let some (_, a, b) := ty.le? | throwError "hint {ty}"
        let (na, fa) ← evalNat a; let (nb, fb) ← evalNat b
        if ← below na nb 0 then m.mvarId!.assign (← if (← read).dry then pure dummy else do prove ty ((← fa) ++ (← fb)))
        else ok := false
      if ok then return ← useB α e t (← instantiateMVars (mkAppN (c0 hintName) (xs.map (·.2)))) R
  let info ← getFunInfo (mkConst (trOf f))
  let mut kind := #[]; let mut names := #[]
  let mut fty := (← getConstInfo f).type
  let exact := (f.toString.splitOn "_loop").length > 1 || ["new", "bitlen"].contains f.getString!
  for x in ts, p in info.paramInfo do
    let k ← if kind.size > 0 && kind.back! == 1 && !(← methods ts[kind.size - 1]!).isEmpty then pure 2
      else if p.hasFwdDeps || fty.bindingBody!.hasLooseBVar 0 || (fty.bindingName!.toString.front.isUpper && (lit? x).isSome) || p.isInstImplicit || (← inferType x).isSort || !(← methods x).isEmpty then pure 1 else pure 0
    kind := kind.push k
    if k == 0 then names := names.push fty.bindingName!
    if k != 2 then fty := fty.bindingBody!
  let gs := (← glob.get).gs
  let mut fixed := #[]; let mut keys := #[]; let mut data := #[]; let mut hs := #[]
  for x in ts, k in kind do
    if k != 0 then fixed := fixed.push x; continue
    let x ← canon x
    let ty ← inferType x
    let v ← absOf x
    let a ← keyOf ty v.abs (names[keys.size]! != `op && names[keys.size]! != `id) exact
    keys := keys.push a; data := data.push x
    if a != .top then hs := hs.push (← coerce ty x v a)
  let s ← context f kind fixed keys (← read).dry ((← read).depth + 1)
  let inst (l : Lin) : M Lin := do
    return { l with ts := ← l.ts.mapM fun (x, k) => return (← canon (x.instantiateRev (gs ++ data)), k) }
  let h := mkAppN (c0 s.nm) (gs ++ data ++ hs)
  let raw ← s.abs.mapNum fun n => return { n with slo := ← n.slo.mapM inst, shi := ← n.shi.mapM inst }
  let cm := CM.of (← s.cm.arr.mapM inst)
  let mut r : Res := ⟨α, e, t, ← pred α raw, .abs raw, h, cm, cm.expr, true⟩
  unless cm.closed do
    let us ← cm.arr.mapM fun l => upper l.expr
    let c := CM.of (us.map (·.1))
    let gs := (cm.arr.zip us).map fun (x, u) => mkNatLE x.expr u.1.expr
    r := { r with cm := c, ce := c.expr, pf := ← rule ``B.cost #[α, r.P, e, t, r.ce, c.expr, h, conjMk gs (us.map (·.2))] }
  if raw.closed then return r
  -- Restates the result in the symbols of the caller.
  let ev (l : Lin) (up : Bool) : M (Option Lin × Facts) :=
    l.ts.foldlM (init := (some (.const l.c), pure #[])) fun (r, fs) (s, k) => do
      let (n, fn) ← evalNat s
      let hi := (k > 0) == up
      let ok := !hi || n.shi.isSome || n.hi < huge
      return (if ok then r.map (·.add (.smul k (if hi then n.up else n.down))) else none, do return (← fs) ++ (← fn))
  let acc ← IO.mkRef (pure #[] : Facts)
  let a ← raw.mapNum fun n => do
    let go (o : Option Lin) (up : Bool) : M (Option Lin) := do
      let some l := o | return none
      let (r, fs) ← ev l up
      acc.modify fun old => return (← old) ++ (← fs)
      return r
    tighten { n with slo := ← go n.slo false, shi := ← go n.shi true } (2 ^ 300)
  let a ← norm α a
  if a == raw then return r
  let fs ← if (← read).dry then pure #[] else do
    let fs ← (← acc.get); pure (fs.foldl (fun r f => if r.any (·.1 == f.1) then r else r.push f) #[])
  withReader (fun c => { c with facts := c.facts ++ fs }) (r.weaken a)

partial def context (f : Name) (kind : Array Nat) (fixed : Array Expr) (keys : Array Abs) (dry : Bool) (depth : Nat) : MetaM Summary := do
  let g ← glob.get
  let key := (f, fixed.map (·.abstract g.gs), keys, dry)
  if let some r := (← thms.get)[key]? then return r
  if let some r := (← thms.get)[(key.1, key.2.1, keys, false)]? then return r
  let ci ← getConstInfo f; let ti ← getConstInfo (trOf f)
  let rec go (ty : Expr) (i : Nat) (fx : List Expr) (xs ds : Array Expr) : MetaM Summary := do
    if i < kind.size then
      if kind[i]! != 0 then return ← go (ty.bindingBody!.instantiate1 fx.head!) (i + 1) fx.tail (xs.push fx.head!) ds
      return ← withLocalDeclD ty.bindingName! ty.bindingDomain! fun x => go (ty.bindingBody!.instantiate1 x) (i + 1) fx (xs.push x) (ds.push x)
    let need := (ds.zip keys).filter (·.2 != .top)
    let inl := (← inlined.get).contains f
    withVars (← need.mapM fun (x, a) => do predAt (← inferType x) a x) fun hs => do
      let root ← scope
      let ctx ← (need.zip hs).foldlM (init := ({ root, dry, depth } : Ctx)) fun ctx ((x, a), h) => do
        let ty ← inferType x
        bindVal ty x ⟨← selfify ty x a, pure h⟩ ctx
      let ctx ← (ds.zip keys).foldlM (init := ctx) fun ctx (x, a) => do
        if inl && a == .top then let ty ← inferType x; bindVal ty x ⟨← selfify ty x a true, pure dummy⟩ ctx else pure ctx
      let plain := (xs.zip kind).filterMap fun (x, k) => if k == 2 then none else some x
      let e := mkAppN (mkConst f) plain; let t := mkAppN (mkConst (trOf f)) xs
      let α := (← inferType e).appArg!
      let r ← (do (← walk α (ci.value!.beta plain) (ti.value!.beta xs) (.synth root)).settle) ctx
      let vs := g.gs ++ ds
      let nm ← if dry then pure Name.anonymous else do
        let nm ← fresh `bound
        addDecl <| .thmDecl { toConstantVal := ⟨nm, [], ← mkForallFVars (vs ++ hs) (← mkB α e t r.P r.ce)⟩
                              value := ← instantiateMVars (← mkLambdaFVars (vs ++ hs) r.pf) }
        pure nm
      let ab (l : Lin) := l.map (·.abstract vs)
      if !dry then trace[bound] "{f} {keys}\n  => {r.getAbs} cost {r.cm}"
      let s : Summary := ⟨nm, Id.run (r.getAbs.mapNum fun n => pure { n with slo := n.slo.map ab, shi := n.shi.map ab }), r.cm.map (·.abstract vs)⟩
      unless dry do s.save f kind keys vs
      return s
  let s ← try withLCtx g.lctx g.insts (go ti.type 0 fixed.toList #[] #[])
    catch ex => throwError "in {f} {toString (keys.map fun k => (k.str.take 24).toString)}:\n{ex.toMessageData}"
  thms.modify (·.insert key s)
  return s

/-- Walks the body at x; the exits go to cont and done. -/
partial def runBody (cf e t x P : Expr) (cont done : Expr → Val → M Expr) : M Res := do
  let open' (b : Expr) (tr : Bool) : MetaM Expr := do
    let mut b ← head (mkApp b x)
    if let some m ← matchMatcherApp? b then b ← head (← reduce b (← eta m.discrs[0]!))
    while tr && b.isAppOf ``Tr.pre do throwError "operands in a loop head"
    unfoldDefinition b
  let r ← walk cf (← open' e.getAppArgs[2]! false) (← open' t.getAppArgs[3]! true) <| .check P fun y v => do
    let some (c, #[z]) ← ctor? y | throwError "loop exit {y}"
    if v.abs == .bot then return ← (if (← read).dry then pure dummy else do mkFalseElim (P.beta #[y]) (← v.pf))
    (if c.cidx == 0 then cont else done) z (← absOf z)
  return { (← r.settle) with m := mkApp e.getAppArgs[2]! x, t := mkApp t.getAppArgs[3]! x }

partial def unroll (β e t : Expr) (k : Nat) : M Res := do
  let a := e.getAppArgs; let α := a[0]!
  let cf := mkApp2 (mkConst ``ControlFlow [0, 0]) α β
  let dn ← IO.mkRef Abs.bot
  let tt := mkLambda `x .default cf (c0 ``True)
  let rec probe (x : Expr) (n : Nat) : M (List Abs) := do
    if n > 140 then throwError "no bound for the loop"
    let nx ← IO.mkRef Abs.bot
    discard <| runBody cf e t x tt (fun y v => do nx.set (← join α (← nx.get) (← elim α v.abs k)); let _ := y; return dummy)
      (fun _ v => do dn.set (← join β (← dn.get) (← elim β v.abs k)); return dummy)
    let b ← nx.get
    if b == .bot then return [b]
    withLocalDeclD `y α fun y => do withLocalDeclD `h (← predAt α b y) fun h => do
      return b :: (← probe y (n + 1) (← bindVal α y ⟨← selfify α y b, pure h⟩))
  let x0 ← canon a[3]!
  let steps ← withReader ({ · with dry := true }) (probe x0 0)
  let d ← dn.get
  let Q ← pred β d
  let rec go (x : Expr) : List Abs → M Res
    | [] => unreachable!
    | b :: bs => do
      let P ← pred α b
      let r ← runBody cf e t x (mkApp4 (c0 ``Step) α β P Q) (fun y v => coerce α y v b) (fun z v => coerce β z v d)
      let at' (y : Expr) := (mkApp e.appFn! y, mkApp t.appFn! y)
      let r2 ← withLocalDeclD `y α fun y => do withLocalDeclD `h (← predAt α b y) fun h => do
        let r ← if b == .bot then dead β (at' y).1 (at' y).2 (.check Q fun _ _ => pure dummy) (pure h)
          else go y bs (← bindVal α y ⟨← selfify α y b, pure h⟩)
        return { r with pf := ← mkLambdaFVars #[y, h] r.pf }
      Res.ifOpen ⟨β, (at' x).1, (at' x).2, Q, .abs d,
        ← rule ``B.unroll #[α, β, P, Q, a[2]!, t.getAppArgs[3]!, x, r.ce, r2.ce, r.pf, r2.pf], r.cm.add r2.cm, cAdd r.ce r2.ce, false⟩
  return { (← go x0 steps) with m := e, t }

partial def loop' (β e t : Expr) : M Res := do
  let a := e.getAppArgs; let α := a[0]!
  let k ← scope
  let cf := mkApp2 (mkConst ``ControlFlow [0, 0]) α β
  let x0 ← canon a[3]!
  let v0 ← absOf x0
  let n0 := (← leavesOf α x0 v0.abs).map (·.2.2)
  let bodyName := (a[2]!.find? fun s => s.isConst && s.constName!.getString! == "body").bind (·.constName?)
  if (← unrolled.get).contains (bodyName.getD .anonymous) then return ← unroll β e t k
  let lastErr ← IO.mkRef (none : Option Exception)
  let res ← withLocalDeclD `s α fun x => do
    let ls ← leavesOf α x .top
    let n := ls.size
    let invProp (p : Plan) : MetaM Expr := return mkAnd (← predAt α p.inv x) (conj p.extras)
    let enter {γ} (p : Plan) (f : Expr → M γ) : M γ := do
      let A ← predAt α p.inv x
      withLocalDeclD `h (← invProp p) fun h => do
        let ns := (← leavesOf α x p.inv).mapIdx fun j (_, s, m) => if p.self[j]! then { m with slo := some (.self s), shi := some (.self s) } else m
        let ctx ← bindVal α x ⟨← setLeaves α x p.inv ns, pure (mkApp3 (c0 ``And.left) A (conj p.extras) h)⟩
        let fs := if p.extras.isEmpty then #[] else p.extras.zip (conjAll p.extras (mkApp3 (c0 ``And.right) A (conj p.extras) h))
        f h { ctx with facts := ctx.facts ++ fs, sub := p.sub ++ ctx.sub, lower := p.lower ++ ctx.lower }
    let probe (p : Plan) (test : Bool) : M (Array Exit × Abs) := withReader ({ · with dry := true }) <| enter p fun _ => do
      let ex ← IO.mkRef #[]; let dn ← IO.mkRef Abs.bot
      discard <| runBody cf e t x (mkLambda `x .default cf (c0 ``True)) (fun y v => do
        let new ← leavesOf α y v.abs
        let old ← ls.mapM fun l => symNum l.2.1
        let chk (up : Bool) : M (Array Bool) := (new.zip ls).mapIdxM fun j (nw, l) => do
          unless test && p.self[j]! do return false
          let s := l.2.1; let y' := (unleaf nw.2.1)
          let fs ← match y' with | some y' => do leafFacts (← inferType y') y' (← absOf y') | none => pure #[]
          let one := mkNatLit 1
          if up then (if (nw.2.2.slo.map (·.coef s)).getD 0 ≥ 1 then (do return (← evalLo (nw.2.2.down.sub (.self s))) ≥ 1) else if s.isAppOf ``List.length then pure false else provable (mkNatLE (mkNatAdd s one) nw.2.1) fs)
          else (if (nw.2.2.shi.map (·.coef s)).getD 0 == 1 then (do return (← evalHi (nw.2.2.up.sub (.self s))) ≤ -1) else pure false)
        let new' ← new.mapM fun l => elimNum l.2.2 (k + 1) (2 ^ 300)
        let x : Exit := ⟨new', old, v.abs.strip, ← chk true, ← chk false⟩
        ex.modify (·.push x); return dummy)
        (fun _ v => do dn.set (← join β (← dn.get) (← elim β v.abs k)); return dummy)
      return (← ex.get, ← dn.get)
    let joinAll (b : Abs) (ex : Array Exit) : MetaM Abs := ex.foldlM (fun b x => join α b x.abs) b
    -- Which leaves change?
    let mut sh := v0.abs.strip
    let mut same := Array.replicate n true
    let mut stable := false
    let mut ex0 := #[]
    for _ in [0:3] do
      let (ex, _) ← probe ⟨sh, Array.replicate n true, #[], [], [], default⟩ true
      ex0 := ex
      same := same.mapIdx fun j b => b && ex.all fun x => let s := some (Lin.self ls[j]!.2.1); x.new[j]!.slo == s && x.new[j]!.shi == s
      let sh' ← joinAll sh ex
      stable := sh' == sh; sh := sh'
      if stable then break
    if ex0.isEmpty then return none
    let ex := ex0
    let unit (j : Nat) (up : Bool) := ex.all (fun x => (if up then x.up else x.down)[j]!) &&
      ex.any fun x => ((if up then x.new[j]!.slo else x.new[j]!.shi).map (·.coef ls[j]!.2.1)) == some 1
    let isLen (j : Nat) := ls[j]!.2.1.isAppOf ``List.length
    let cands := ((List.range n).filter (fun j => !same[j]! && !isLen j) ++ (List.range n).filter (fun j => !same[j]! && isLen j)).flatMap fun j => [true, false].filterMap fun up => if unit j up then some (j, up) else none
    for (i, up) in cands do
      let si := ls[i]!.2.1
      let mut rng := (← leavesOf α x sh).map (·.2.2)
      let mx ← maxOf ls[i]!.1
      rng := rng.set! i (if up then ⟨n0[i]!.lo, mx, none, none⟩ else ⟨0, n0[i]!.hi, none, none⟩)
      let mk (same : Array Bool) (sh : Abs) (rng : Array Num) : MetaM Abs := do norm α (← setLeaves α x sh (rng.mapIdx fun j r => if same[j]! then n0[j]! else r))
      let mut plan : Plan := { inv := ← mk same sh rng, self := same.map not }
      let mut shp := sh
      let mut grow := Array.replicate n false
      let mut failed := false
      for round in [0:14] do
        let (ex, dn) ← try probe plan true catch err => lastErr.set (some err); failed := true; break
        unless ex.all (fun x => (if up then x.up else x.down)[i]!) && !ex.isEmpty do failed := true; break
        let same' := same.mapIdx fun j b => b && ex.all fun x => let a := x.new[j]!; let o := n0[j]!
          a.lo ≥ o.lo && a.hi ≤ o.hi && (o.slo.isNone || o.slo == a.slo) && (o.shi.isNone || o.shi == a.shi)
        if same' != same then
          rng := rng.mapIdx fun j r => if same[j]! then n0[j]!.strip else r
          same := same'
          plan := { plan with inv := ← mk same shp rng, self := same.map not }
          continue
        let delta (x : Exit) (j : Nat) (hi : Bool) : M (Option Int) := do
          let some l := (if hi then x.new[j]!.shi else x.new[j]!.slo) | return none
          let s := ls[j]!.2.1
          unless l.coef s == 1 do return none
          let d ← (if hi then evalHi else evalLo) (l.sub (.self s))
          return if d.natAbs < huge then some d else none
        let ds ← ex.filterMapM (delta · i (!up))
        let s : Nat := max 1 (ds.foldl (fun m d => min m d.natAbs) big)
        let oldHi := ex.foldl (fun m x => max m x.old[i]!.hi) 0
        let N : Lin ← if !up || oldHi < huge then pure (.const (oldHi + 1)) else do
          let us ← ex.mapM fun x => do elimLin x.old[i]!.up true k
          pure ((us.foldl (Lin.zip max) {}).add (.const 1))
        if up && (N.c ≥ huge || (N.ts.isEmpty && oldHi ≥ mx)) then failed := true; break
        let num := if up then mkNatSub N.expr si else si
        let μ := if s == 1 then num else mkApp2 (mkApp4 (mkConst ``HDiv.hDiv [0,0,0]) (c0 ``Nat) (c0 ``Nat) (c0 ``Nat) (mkApp2 (mkConst ``instHDiv [0]) (c0 ``Nat) (c0 ``Nat.instDiv))) (mkNatAdd num (mkNatLit (s - 1))) (mkNatLit s)
        let μ0 ← canon (μ.replaceFVar x x0)
        let (Mu, _) ← withReader ({ · with dry := true }) (upper μ0)
        let mut extras := #[]; let mut sub := []; let mut lower := []
        let mut rng' := rng
        for j in [0:n] do
          if same[j]! then continue
          let sj := ls[j]!.2.1
          let lo := ex.foldl (fun m x => min m x.new[j]!.lo) rng[j]!.lo
          let hi := ex.foldl (fun m x => max m x.new[j]!.hi) rng[j]!.hi
          if j == i then
            let lo' := ex.foldl (fun m x => min m x.new[j]!.lo) n0[j]!.lo
            let hi' := ex.foldl (fun m x => max m x.new[j]!.hi) n0[j]!.hi
            rng' := rng'.set! j (if up then ⟨n0[j]!.lo, hi', none, none⟩ else ⟨lo', n0[j]!.hi, none, if n0[j]!.hi ≥ mx then n0[j]!.shi else none⟩)
            if !up then
              sub := (sj, { n0[j]! with slo := none }) :: sub
              if let some u := n0[j]!.shi then extras := extras.push (mkNatLE (u.plusNeg sj) u.expr)
            continue
          if !(← small ls[j]!.1) then rng' := rng'.set! j (← topNum ls[j]!.1); continue
          if !grow[j]! && lo == rng[j]!.lo && hi == rng[j]!.hi then continue
          let gh ← ex.mapM (delta · j true); let gl ← ex.mapM (delta · j false)
          let glo : Int := if gl.all (·.isSome) then gl.foldl (fun m d => min m d.get!) (big : Int) else -1
          let lo := if glo ≥ 0 then n0[j]!.lo else if round < 2 then lo else 0
          if gh.all (·.isSome) && (n0[j]!.hi < huge || n0[j]!.shi.isSome) then
            let hiE := ex.foldl (fun m x => max m x.new[j]!.hi) n0[j]!.hi
            let cap := if grow[j]! && (2 * hiE ≤ rng[j]!.hi || hiE == rng[j]!.hi) then hiE else 2 ^ 300
            grow := grow.set! j true
            let g : Int := gh.foldl (fun m d => max m d.get!) 0
            let Bd := n0[j]!.up.add (Mu.smul g)
            if g > 0 then extras := extras.push (mkNatLE (Bd.plusNeg (mkNatAdd sj (mkNatMul (mkNatLit g.toNat) μ))) Bd.expr)
            else if n0[j]!.shi.isSome then extras := extras.push (mkNatLE (Bd.plusNeg sj) Bd.expr)
            let d := if glo ≥ 0 then n0[j]!.slo else none
            if let some d := d then extras := extras.push (mkNatLE d.expr (d.plusNeg sj))
            rng' := rng'.set! j ⟨lo, min cap (min (← maxOf ls[j]!.1) (← evalHi Bd).toNat), none, none⟩
            sub := (sj, ⟨lo, 0, d, some Bd⟩) :: sub
            let other ← ex.mapM (delta · i up)
            if glo > 0 && s == 1 && n0[i]!.isConst && other.all (·.map Int.natAbs == some 1) then
              let d0 := n0[j]!.down; let gi := mkNatMul (mkNatLit glo.toNat) si; let g0 := mkNatLit (glo.toNat * n0[i]!.lo)
              extras := extras.push (mkNatLE (mkNatAdd d0.expr (if up then gi else g0)) (d0.plusNeg (mkNatAdd sj (if up then g0 else gi))))
              lower := (sj, si, d0, if up then glo else -glo, (n0[i]!.lo : Int)) :: lower
          else
            let mj ← maxOf ls[j]!.1
            if round ≥ 2 && Mu.ts.isEmpty && Mu.c ≤ 40 && (← small ls[j]!.1) then failed := true
            rng' := rng'.set! j ⟨lo, if round < 2 then hi else mj, none, none⟩
        if failed then break
        let shp' ← joinAll shp ex
        if round ≥ 3 && (← mk same shp' rng') != (← mk same shp rng') && Mu.ts.isEmpty && Mu.c ≤ 40 then failed := true; break
        shp := if round ≥ 3 then widen shp shp' else shp'
        rng := rng'
        let plan' : Plan := ⟨← mk same shp rng, same.map not, extras, sub, lower, μ⟩
        if plan' != plan then plan := plan'; continue
        -- The plan is stable: prove it.
        let p := plan
        let Q ← pred β dn
        let I ← mkLambdaFVars #[x] (← invProp p); let μf ← mkLambdaFVars #[x] μ
        let inv (y : Expr) (v : Val) (more : Array Expr) : M (Expr × Array Expr) := do
          if (← read).dry then return (dummy, more)
          let mut fs := #[]
          for (ty, s, _) in ← leavesOf α y v.abs do
            if let some z := unleaf s then let _ := ty; fs := fs ++ (← leafFacts (← inferType z) z (← absOf z))
          let es ← p.extras.mapM fun g => canon (g.replaceFVar x y)
          let A ← predAt α p.inv y
          return (mkApp4 (c0 ``And.intro) A (conj es) (← coerce α y v p.inv) (conjMk es (← es.mapM (prove · fs))),
            ← more.mapM (prove · fs))
        let r ← enter p fun h => do
          let r ← runBody cf e t x (mkAppN (c0 ``Next) #[α, β, I, μf, Q, x]) (fun y v => do
            let g := mkNatLT (← canon (μ.replaceFVar x y)) μ
            let (h1, h2) ← inv y v #[g]
            return mkApp4 (c0 ``And.intro) (I.beta #[y]) g h1 h2[0]!) (fun z v => coerce β z v dn)
          return { r with pf := ← mkLambdaFVars #[x, h] r.pf }
        let cnt := Mu.add (.const 1)
        let (h0, hn) ← inv x0 v0 #[mkNatLE (mkNatAdd μ0 (mkNatLit 1)) cnt.expr]
        return some (← Res.ifOpen ⟨β, e, t, Q, .abs dn,
          ← rule ``B.loop #[α, β, Q, a[2]!, t.getAppArgs[3]!, I, μf, r.ce, a[3]!, cnt.expr, r.pf, h0, hn[0]!],
          ← r.cm.smul cnt, mkApp2 (c0 ``Cost.smul) cnt.expr r.ce, false⟩)
    return none
  if let some r := res then return r
  try unroll β e t k catch err => throw ((← lastErr.get).getD err)
end

initialize registerTraceClass `bound

partial def assumeVal (y : Expr) (v : Val) : M Ctx := do
  let ty ← inferType y
  let some (c, fs) ← ctor? y | update y ⟨← selfify ty y v.abs, v.pf⟩
  (fs.zip (← fieldVals ty y v c.cidx fs)).foldlM (init := ← read) fun ctx (f, w) => assumeVal f w ctx

/-- What `fun v => thm.post .. (pattern v)` says of v. -/
def elemHyp (P : Expr) (post : Name) : MetaM Abs := lambdaTelescope P fun vs b => do
  let a := (Abs.parse (strOf (← getConstInfo post).value!).toList).1
  let ctx ← assumeVal (← canon b.appArg!) ⟨a, pure dummy⟩ {}
  return (← absOf vs[0]! ctx).abs.strip

/-- The context that the hypotheses of a statement give. -/
def hyps (xs : Array Expr) : MetaM Ctx := do
  let mut ctx : Ctx := { root := ← scope }
  for x in xs do
    unless ← isProof x do continue
    let h ← instantiateMVars (← inferType x)
    if h.le?.isSome then
      let h ← canon h
      if let some b := h.appArg!.nat? then
        ctx ← refine h.appFn!.appArg! (fun n => { n with hi := min n.hi b }) (pure #[(h, x)]) ctx
      else
        let b := h.appFn!.appArg!.nat?.get!
        ctx ← refine h.appArg! (fun n => { n with lo := max n.lo b }) (pure #[(h, x)]) ctx
    else if h.isAppOfArity ``All 3 then
      let y ← canon h.appArg!.appArg!; let yt ← inferType y
      let b := h.appFn!.appArg!.bindingBody!.appArg!
      let post := h.appFn!.appArg!.bindingBody!.getAppFn.constName!.getPrefix ++ `abs
      let el ← if (← getEnv).contains post then elemHyp h.appFn!.appArg! post else do
        let q := Abs.seq (match b.nat? with | some k => ⟨0, k, none, none⟩ | none => ⟨0, big, none, some (.self b)⟩) .top
        pure (if h.appFn!.appFn!.appArg!.isAppOf ``Prod then .data [some [q, .top]] else q)
      ctx ← (do let v ← absOf y; update y (← numVal yt y (← getNum yt v.abs) (leafFacts yt y v) el (pure x))) ctx
    else
      let some s := (← getConstInfo (h.getAppFn.constName!.getPrefix ++ `abs)).value! |>.consumeMData |> fun | .lit (.strVal s) => some s | _ => none
        | throwError "hypothesis {h}"
      let a := (Abs.parse s.toList).1
      ctx ← assumeVal (← canon h.appArg!) ⟨a, pure x⟩ ctx
  return ctx

/-- `bound_theorem n : ∀ [Wt] [H] d (hb : HB H d) xs, hyps → B m t P c`. A hypothesis is `thm.post v`, `e ≤ k` or
`k ≤ e` for a numeral k, or `All p xs`, where p is `thm.post` or a bound on a length. If P is `_` it becomes
`n.post`, else it is a conjunction of inequalities on the result; if c is `_` the bound found is used. -/
elab "bound_theorem " n:ident " : " stx:term : command => liftTermElabM do
  let ty ← Term.elabType stx
  Term.synthesizeSyntheticMVarsNoPostponing
  let nm := (← getCurrNamespace) ++ n.getId
  forallBoundedTelescope (← instantiateMVars ty) (some 4) fun gs rest => do
    glob.set ⟨gs, gs[0]!, some gs[3]!, ← getLCtx, ← getLocalInstances⟩
    tys.set {}; shapes.set {}; load
    forallTelescope rest fun xs g => do
      let ctx ← hyps xs
      let a := g.getAppArgs
      let r ← (do (← walk a[1]! a[2]! (mkApp (c0 ``Tr.call) a[3]!).appArg! (.synth (if a[4]!.getAppFn.isMVar then 0 else ctx.root))).settle) ctx
      let r ← if a[4]!.getAppFn.isMVar then do
          let v ← mkLambdaFVars gs r.P
          addDecl <| .defnDecl <| mkDefinitionValEx (nm ++ `post) [] (← inferType v) v .«abbrev» .safe [nm ++ `post]
          addDecl <| .defnDecl <| mkDefinitionValEx (nm ++ `abs) [] (c0 ``String) (mkStrLit r.getAbs.str) .«abbrev» .safe [nm ++ `abs]
          pure { r with P := mkAppN (c0 (nm ++ `post)) gs }
        else r.mono a[4]! (.abs .top) (fun z _ => do
          let gs := (splitAnd (← canon (a[4]!.beta #[z])) dummy).map (·.1)
          return conjMk gs (← gs.mapM (prove · #[]))) ctx
      let no ← nOmega.get; let nt ← counter.get; let lg := toString (r.cm.arr.map (·.c.toNat.log2))
      logInfo (m!"{nm}: " ++ r.cm.msg ++ m!"; log2 {lg}; omega {no}, theorems {nt}")
      let (pf, ce) ← if a[5]!.getAppFn.isMVar then pure (r.pf, r.ce) else do
        let gs ← ((parts r.ce).zip (parts a[5]!)).mapM fun (x, y) => canon (mkNatLE x y)
        pure (← rule ``B.cost #[r.α, r.P, r.m, r.t, r.ce, a[5]!, r.pf, conjMk gs (← gs.mapM fun g => (omegaBy #[] g : MetaM _))], a[5]!)
      addDecl <| .thmDecl { toConstantVal := ⟨nm, [], ← mkForallFVars (gs ++ xs) (← mkB a[1]! a[2]! a[3]! r.P ce)⟩
                            value := ← instantiateMVars (← mkLambdaFVars (gs ++ xs) pf) }

/-- `bound_le n : ∀ gs x, a.post .. v → b.post .. w`, where v and w are x or constructors applied to x. -/
elab "bound_le " n:ident " : " stx:term : command => liftTermElabM do
  let ty ← instantiateMVars (← Term.elabType stx)
  forallBoundedTelescope ty (some 4) fun gs rest => do
    glob.set ⟨gs, gs[0]!, some gs[3]!, ← getLCtx, ← getLocalInstances⟩
    tys.set {}; shapes.set {}; load
    forallTelescope rest fun xs g => do
      let ctx ← hyps xs
      let a := (Abs.parse (strOf (← getConstInfo (g.getAppFn.constName!.getPrefix ++ `abs)).value!).toList).1
      let y ← canon g.appArg!
      let pf ← coerce (← inferType y) y (← absOf y ctx) a ctx
      addDecl <| .thmDecl { toConstantVal := ⟨(← getCurrNamespace) ++ n.getId, [], ty⟩
                            value := ← instantiateMVars (← mkLambdaFVars (gs ++ xs) pf) }

elab "bound_open " fs:ident* : command => liftTermElabM do
  for f in fs do let n ← realizeGlobalConstNoOverloadWithInfo f; opened.modify (·.insert n)

elab "bound_keep" : command => keep.set true

elab "bound_inline " fs:ident* : command => liftTermElabM do
  for f in fs do let n ← realizeGlobalConstNoOverloadWithInfo f; inlined.modify (·.insert n)

elab "bound_unroll " fs:ident* : command => liftTermElabM do
  for f in fs do let n ← realizeGlobalConstNoOverloadWithInfo f; unrolled.modify (·.insert n)

end Sylvanite.Leak.Bound.An
