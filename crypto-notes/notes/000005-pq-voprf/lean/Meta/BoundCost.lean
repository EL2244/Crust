import Meta.BoundEval
/-! Untrusted. Costs and results of the walk. -/
open Lean Meta Aeneas.Std

namespace Sylvanite.Leak.Bound.An
open Instrument

structure CM where (s a h b : Lin := {})
  deriving BEq, Inhabited
def CM.arr (c : CM) := #[c.s, c.a, c.h, c.b]
def CM.of (x : Array Lin) : CM := ⟨x[0]!, x[1]!, x[2]!, x[3]!⟩
def CM.closed (c : CM) := c.arr.all (·.ts.isEmpty)
def CM.expr (c : CM) : Expr := mkAppN (c0 ``Cost.mk) (c.arr.map (·.expr))
def CM.add (c d : CM) : CM := ⟨c.s.add d.s, .zip max c.a d.a, c.h.add d.h, c.b.add d.b⟩
def CM.max (c d : CM) : CM := .of ((c.arr.zip d.arr).map fun (x, y) => .zip Max.max x y)
def CM.steps (n : Nat) : CM := { s := .const n }
def CM.map (f : Expr → Expr) (c : CM) : CM := .of (c.arr.map (·.map f))
def CM.smul (n : Lin) (c : CM) : MetaM CM := do
  let m (x : Lin) : MetaM Lin :=
    if n.ts.isEmpty then pure (x.smul n.c) else if x.ts.isEmpty then pure (n.smul x.c) else throwError "cost {n} times {x}"
  return ⟨← m c.s, c.a, ← m c.h, ← m c.b⟩
def CM.msg (c : CM) : MessageData := m!"⟨{c.s}, {c.a}, {c.h}, {c.b}⟩"
instance : ToMessageData CM := ⟨CM.msg⟩

inductive Out
  | abs (a : Abs)
  | raw (R : Option (Expr × Abs))

/-- `pf : B m t P ce`, where `ce` evaluates to at most `cm` and equals `cm.expr` if `lit`. -/
structure Res where
  (α m t P : Expr) (out : Out) (pf : Expr) (cm : CM) (ce : Expr) (lit : Bool := false)
instance : Inhabited Res := ⟨⟨default, default, default, default, .abs .top, default, {}, default, false⟩⟩

def wt : MetaM Expr := return (← glob.get).wt
def rule (n : Name) (xs : Array Expr) : MetaM Expr := return mkAppN (c0 n) (#[← wt] ++ xs)
def mkB (α m t P c : Expr) : MetaM Expr := rule ``B #[α, m, t, P, c]
def cAdd (a b : Expr) := mkApp2 (c0 ``Cost.add) a b
def bleRfl (c d : Expr) : Expr :=
  mkApp3 (c0 ``Cost.le_of_ble) c d (mkApp2 (mkConst ``Eq.refl [1]) (c0 ``Bool) (c0 ``Bool.true))
def natMax (a b : Expr) := mkApp4 (mkConst ``Max.max [0]) (c0 ``Nat) (c0 ``Nat.instMax) a b

/-- The four components of a cost term. -/
partial def parts (ce : Expr) : Array Expr :=
  let a := ce.getAppArgs
  if ce.isAppOfArity ``Cost.mk 4 then a
  else if ce.isConstOf ``one then (CM.steps 1).arr.map (·.expr)
  else if ce.isAppOfArity ``Cost.add 2 then
    ((parts a[0]!).zip (parts a[1]!)).mapIdx fun i (x, y) => if i == 1 then natMax x y else mkNatAdd x y
  else if ce.isAppOfArity ``Cost.max 2 then ((parts a[0]!).zip (parts a[1]!)).map fun (x, y) => natMax x y
  else (parts a[1]!).mapIdx fun i x => if i == 1 then x else mkNatMul a[0]! x

def costLe (ce : Expr) (d : CM) (fs : Array Fact := #[]) : M Expr := do
  if (← read).dry then return dummy
  if !ce.hasFVar && d.closed then return bleRfl ce d.expr
  let gs := ((parts ce).zip d.arr).map fun (x, y) => mkNatLE x y.expr
  return conjMk gs (← gs.mapM fun g => if fs.isEmpty then (omegaBy #[] g : MetaM _) else prove g fs)

def Res.toCost (r : Res) (d : CM) : M Res := do
  if r.lit && r.cm == d then return r
  return { r with cm := d, ce := d.expr, lit := true
                  pf := ← rule ``B.cost #[r.α, r.P, r.m, r.t, r.ce, d.expr, r.pf, ← costLe r.ce d] }
def Res.settle (r : Res) : M Res := r.toCost r.cm
def Res.ifOpen (r : Res) : M Res := if r.cm.closed && r.ce.approxDepth < 16 then pure r else r.settle

/-- An upper bound on e in the symbols of the function, with its proof. -/
def upper (e : Expr) : M (Lin × Expr) := do
  let e ← canon e
  let (n, fs) ← evalNat e
  let l ← if n.hi < huge then pure (.const n.hi) else do
    let some u := n.shi | throwError "unbounded: {e} : {n}"
    let u ← elimLin u true (← read).root
    let u ← u.ts.foldlM (init := Lin.const u.c) fun r (s, c) => do
      let k ← symNum s
      return if c < 0 then r.add (.const (c * k.lo)) else if k.hi < huge then r.add (.const (c * k.hi)) else r.add (.smul c (.self s))
    if u.c ≥ huge then throwError "unbounded: {e} : {n}"
    pure { u with c := max u.c 0 }
  return (l, ← if (← read).dry then pure dummy else do prove (mkNatLE e l.expr) (← fs))

def unfoldPrim (t : Expr) : MetaM Expr := do
  if let .const n _ := t.getAppFn then
    if (`Sylvanite.Leak.Prim).isPrefixOf n && n != ``Prim.ops then return (← unfoldDefinition t).headBeta
  return t

/-- A proof of `W t c` for the trace of a primitive. -/
def wOf (t : Expr) : M (CM × Expr × Expr) := do
  let u ← unfoldPrim t
  if u.isAppOfArity ``Prim.ops 1 then
    let (l, h) ← upper u.appArg!
    let c : CM := { s := l }
    return (c, c.expr, ← rule ``W.ops #[u.appArg!, l.expr, h])
  if u.isAppOfArity ``List.cons 3 && u.appArg!.isAppOfArity ``Prim.ops 1 then
    let n := u.appArg!.appArg!
    let (l, h) ← upper n
    let c : CM := { s := l }
    let w ← rule ``W.append #[← mkListLit (c0 ``Ev) [u.appFn!.appArg!], u.appArg!, c0 ``one, c.expr,
      ← rule ``W.see #[u.appFn!.appArg!.appArg!], ← rule ``W.ops #[n, l.expr, h]]
    return ((CM.steps 1).add c, cAdd (c0 ``one) c.expr, w)
  let some (_, [e]) := u.listLit? | throwError "trace {t}"
  if e.isAppOf ``Ev.alloc then
    let (l, h) ← upper e.appArg!
    let c : CM := { s := .const 1, a := l }
    return (c, c.expr, ← rule ``W.alloc #[e.appArg!, l.expr, h])
  if e.isAppOf ``Ev.pub then
    let v := e.appArg!
    if let some (_, [x]) := v.listLit? then return (.steps 1, c0 ``one, ← rule ``W.pub #[x])
    let a := v.getAppArgs
    let (l, h) ← upper (mkApp2 (mkConst ``List.length [0]) a[0]! a[3]!)
    let ce := mkAppN (c0 ``Cost.mk) #[mkNatAdd l.expr (mkNatLit 1), mkNatLit 0, mkNatLit 0, mkNatLit 0]
    return ({ s := l.add (.const 1) }, ce, ← rule ``W.pubMap #[a[0]!, a[2]!, a[3]!, l.expr, h])
  return (.steps 1, c0 ``one, ← if e.isAppOf ``Ev.op then rule ``W.op #[] else rule ``W.see #[e.appArg!])

def learn (r : Res) (a h : Expr) : M Val := do
  let v ← match r.out with
    | .abs x => pure ⟨x, pure h⟩
    | .raw R => do
      let t ← canon (r.P.beta #[a])
      fromPost r.α a (splitAnd t (hint h t)) R
  return ⟨← selfify r.α a v.abs, v.pf⟩

partial def bindVal (ty x : Expr) (v : Val) : M Ctx := do
  let ctx := { ← read with env := (← read).env.insert x v }
  let .ind ``Prod .. ← shape ty | return ctx
  let xs ← fields ty x
  let vs ← fieldVals ty x v 0 xs
  (xs.zip vs).foldlM (init := ctx) fun ctx (y, w) => do
    let t ← inferType y
    bindVal t y ⟨← selfify t y w.abs, w.pf⟩ ctx

def hypTy (r : Res) (a : Expr) : MetaM Expr := match r.out with
  | .abs x => predAt r.α x a
  | .raw _ => pure (r.P.beta #[a])

/-- Runs k under `a` and `P a`. -/
def under {β} (r : Res) (k : Expr → Expr → Val → M β) : M β :=
  withLocalDeclD `a r.α fun a => do withLocalDeclD `h (← hypTy r a) fun h => do
    let v ← learn r a h
    let mut ctx ← bindVal r.α a v
    if r.m.isAppOfArity ``Aeneas.Std.Array.index_usize 4 && r.out matches .raw _ then
      let i ← canon r.m.appArg!
      if let (true, some n) := (isPath i, lit? r.m.getAppArgs[1]!) then
        let t ← canon (r.P.beta #[a])
        let s := r.m.getAppArgs[2]!
        ctx ← refine (← leaf (← inferType i) i) (fun m => { m with hi := min m.hi (n - 1) })
          (do return #[(splitAnd t (hint h t)).back!] ++ (← leafFacts (← inferType s) (← canon s) Val.top)) ctx
    k a h v ctx

inductive Tail
  | free
  | synth (k : Nat)
  | check (P : Expr) (k : Expr → Val → M Expr)

def Res.mono (r : Res) (P : Expr) (out : Out) (k : Expr → Val → M Expr) : M Res := do
  let f ← under r fun a h v => do mkLambdaFVars #[a, h] (← k a v)
  return { r with P, out, pf := ← rule ``B.mono #[r.α, r.P, P, r.m, r.t, r.ce, r.pf, f] }

def Res.weaken (r : Res) (a : Abs) : M Res := do
  if let .abs x := r.out then if x == a then return r
  r.mono (← pred r.α a) (.abs a) fun z v => coerce r.α z v a

def Res.finish (r : Res) : Tail → M Res
  | .free => pure r
  | .synth k => do
    let a ← under r fun _ _ v => elim r.α v.abs k
    r.weaken (← norm r.α a)
  | .check P k => r.mono P (.abs .top) k

def Res.getAbs (r : Res) : Abs := match r.out with | .abs a => a | _ => .top

partial def head (t : Expr) : MetaM Expr := do
  let t := t.consumeMData.headBeta
  let f := t.getAppFn; let a := t.getAppArgs
  if (f.isConstOf ``Prod.fst || f.isConstOf ``Prod.snd) && a.size ≥ 3 then
    let mut p ← head a[2]!
    if let .const n _ := p.getAppFn then
      if (`Sylvanite.Leak.Of).isPrefixOf n then p ← head (← unfoldDefinition p)
    if p.isAppOfArity ``Prod.mk 4 then head (mkAppN (if f.isConstOf ``Prod.fst then p.appFn!.appArg! else p.appArg!) a[3:])
    else return t
  else if f.isConstOf ``uncurry && a.size ≥ 5 then
    let p := a[4]!
    let (x, y) := if p.isAppOfArity ``Prod.mk 4 then (p.appFn!.appArg!, p.appArg!) else (.proj ``Prod 0 p, .proj ``Prod 1 p)
    head (mkAppN a[3]! (#[x, y] ++ a[5:]))
  else return t

partial def eta (d : Expr) : MetaM Expr := do
  let ty ← inferType d
  let .ind n ls ps cs true ← shape ty | return d
  return mkAppN (mkAppN (mkConst cs[0]!.1 ls) ps) (← (← fields ty d).mapM fun x => if n == ``Prod then eta x else pure x)

def setDiscr (e d : Expr) : MetaM Expr := do
  let some m ← matchMatcherApp? e | throwError "matcher {e}"
  return { m with discrs := #[d] }.toExpr
def reduce (e d : Expr) : MetaM Expr := do
  let .reduced r ← reduceMatcher? (← setDiscr e d) | throwError "cannot reduce {e} at {d}"
  return r

/-- Forgets what seldom matters, so that calls share theorems. -/
partial def keyOf (ty : Expr) (a : Abs) (outer : Bool) (exact := true) : MetaM Abs := do
  match a.strip, ← shape ty with
  | .num n, .num _ mx =>
    if mx == 255 && outer then return .top
    if (mx ≥ big && !(← tracked ty)) && !(exact && n.hi < 2 ^ 48) then return .top
    norm ty (.num n)
  | .data cs, .ind _ _ _ ts _ =>
    norm ty (.data (← (cs.zip ts.toList).mapM fun (c, t) => c.mapM fun c => (c.zip t.2.toList).mapM fun (x, t) => keyOf t x false))
  | .seq l e, .seq _ et _ => if e.closed then norm ty (.seq l e) else norm ty (.seq l (← keyOf et e false))
  | .back .., _ => throwError "a borrow is passed on"
  | a, _ => norm ty a

structure Summary where
  (nm : Name) (abs : Abs) (cm : CM)
  deriving Inhabited
initialize thms : IO.Ref (Std.HashMap (Name × Array Expr × Array Abs × Bool) Summary) ← IO.mkRef {}
initialize loaded : IO.Ref Bool ← IO.mkRef false

/-- The linear lower and upper bound of each number in the summary's value, then the four components of its cost. -/
def Summary.lins (s : Summary) : Array (Option Lin) := Id.run do
  let (_, r) := (s.abs.mapNum (m := StateM (Array (Option Lin))) fun n => do modify (· ++ #[n.slo, n.shi]); return n).run #[]
  return r ++ s.cm.arr.map some
def Summary.save (s : Summary) (f : Name) (kind : Array Nat) (keys : Array Abs) (vs : Array Expr) : MetaM Unit := do
  let ls := s.lins
  let syms := (ls.toList.flatMap fun l => (l.map (·.ts.map (·.1))).getD []).eraseDups
  let enc (l : Option Lin) := match l with
    | none => "-"
    | some l => ",".intercalate (toString l.c :: l.ts.flatMap fun (x, k) => [toString (syms.idxOf x), toString k])
  let str := "|".intercalate [f.toString, "".intercalate (kind.toList.map toString), " ".intercalate (keys.toList.map Abs.str),
    s.abs.str, " ".intercalate (ls.toList.map enc)]
  let v ← mkLambdaFVars vs (← mkAppM ``Prod.mk #[mkStrLit str, ← mkListLit (c0 ``Nat) (syms.map (·.instantiateRev vs))])
  addDecl <| .defnDecl <| mkDefinitionValEx (s.nm ++ `info) [] (← inferType v) v .«abbrev» .safe [s.nm ++ `info]

def strOf (e : Expr) : String := match e.consumeMData with | .lit (.strVal s) => s | _ => ""

/-- Reads the predicates and summaries of imported modules. -/
def load : MetaM Unit := do
  if ← loaded.get then return
  loaded.set true
  let env ← getEnv; let gs := (← glob.get).gs
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    let m := m.replacePrefix `Sylvanite.Proof `Sylvanite
    unless (`Sylvanite.Leak).isPrefixOf m do continue
    for c in d.constants do
      let .str p s := c.name | continue
      if s == "abs" && p.getPrefix == m ++ `pred then
        let ty := (← instantiateForall (← getConstInfo p).type gs).bindingDomain!
        let k := ((← normTy ty).abstract gs, (Abs.parse (strOf c.value!).toList).1)
        preds.modify fun t => t.insertIfNew k p
      if s == "info" && p.getPrefix == m ++ `bound then
        let b := c.value!.getLambdaBody
        let [f, kind, keys, a, ls] := (strOf b.appFn!.appArg!).splitOn "|" | continue
        let syms := ((b.appArg!.listLit?.map (·.2)).getD []).toArray
        let dec (x : String) : Option Lin := if x == "-" then none else
          let xs := (x.splitOn ",").map String.toInt!
          let rec go : List Int → List (Expr × Int) | i :: k :: r => (syms[i.toNat]!, k) :: go r | _ => []
          some ⟨go xs.tail, xs.head!⟩
        let ls := ((ls.splitOn " ").map dec).toArray
        let (a, i) := ((Abs.parse a.toList).1.mapNum (m := StateM Nat) fun n => do
          let i ← modifyGet fun i => (i, i + 2); return { n with slo := ls[i]!, shi := ls[i + 1]! }).run 0
        let ty := (← getConstInfo p).type
        let k := ty.getNumHeadForalls - gs.size
        let fixed := (ty.getForallBody.getAppArgs[3]!.getAppArgs.zip kind.toList.toArray).filterMap fun (x, c) =>
          if c == '0' then none else some (x.lowerLooseBVars k k)
        let keys := if keys == "" then #[] else ((keys.splitOn " ").map fun x => (Abs.parse x.toList).1).toArray
        thms.modify (·.insert (f.toName, fixed, keys, false) ⟨p, a, .of (ls[i:].toArray.map (·.get!))⟩)

initialize opened : IO.Ref NameSet ← IO.mkRef {}
initialize inlined : IO.Ref NameSet ← IO.mkRef {}
initialize unrolled : IO.Ref NameSet ← IO.mkRef {}

end Sylvanite.Leak.Bound.An
