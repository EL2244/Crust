import Meta.Instrument
import Sylvanite.Proof.Leak.Bound.Hasher
/-! Untrusted. Abstract values for the bound analysis and the propositions that they stand for. -/
open Lean Meta Aeneas.Std

namespace Sylvanite.Leak.Bound.An
open Instrument

structure Lin where
  ts : List (Expr × Int) := []
  c : Int := 0
  deriving BEq, Hashable, Inhabited

namespace Lin
def coef (l : Lin) (s : Expr) : Int := (l.ts.lookup s).getD 0
def sort (ts : List (Expr × Int)) := (ts.filter (·.2 != 0)).mergeSort fun a b => !(Expr.lt b.1 a.1)
def zip (f : Int → Int → Int) (a b : Lin) : Lin :=
  let ks := (a.ts.map (·.1)) ++ (b.ts.map (·.1)).filter fun s => (a.ts.lookup s).isNone
  ⟨sort (ks.map fun s => (s, f (a.coef s) (b.coef s))), f a.c b.c⟩
def add := zip (· + ·)
def sub := zip (· - ·)
def smul (k : Int) (a : Lin) : Lin := ⟨sort (a.ts.map fun (s, x) => (s, k * x)), k * a.c⟩
def const (c : Int) : Lin := ⟨[], c⟩
def self (s : Expr) : Lin := ⟨[(s, 1)], 0⟩
def map (f : Expr → Expr) (l : Lin) : Lin := { l with ts := l.ts.map fun (s, x) => (f s, x) }
def part (l : Lin) (pos : Bool) : Option Expr :=
  let sg (x : Int) : Nat := if pos then x.toNat else (-x).toNat
  let xs := (l.ts.filterMap fun (s, x) => if sg x == 0 then none else some (if sg x == 1 then s else mkNatMul (mkNatLit (sg x)) s))
    ++ if sg l.c == 0 then [] else [mkNatLit (sg l.c)]
  match xs with | [] => none | x :: xs => some (xs.foldl mkNatAdd x)
def expr (l : Lin) : Expr := (l.part true).getD (mkNatLit 0)
def plusNeg (l : Lin) (t : Expr) : Expr := match l.part false with | some n => mkNatAdd t n | none => t
end Lin

structure Num where
  (lo hi : Nat)
  (slo shi : Option Lin := none)
  deriving BEq, Hashable, Inhabited

def big : Nat := 18446744073709551615
def huge : Nat := 2 ^ 56
def Num.const (k : Nat) : Num := ⟨k, k, none, none⟩
def Num.strip (n : Num) : Num := ⟨n.lo, n.hi, none, none⟩
def Num.isConst (n : Num) := n.lo == n.hi
def Num.up (n : Num) : Lin := n.shi.getD (.const n.hi)
def Num.down (n : Num) : Lin := n.slo.getD (.const n.lo)
def Num.join (a b : Num) : Num :=
  let u := if a.shi.isNone && b.shi.isNone then none
    else if (a.shi.isNone && a.hi ≥ huge) || (b.shi.isNone && b.hi ≥ huge) then none else some (Lin.zip max a.up b.up)
  let d := if a.slo.isNone && b.slo.isNone then none else some (Lin.zip min a.down b.down)
  let ne (l : Option Lin) := l.filter (!·.ts.isEmpty)
  ⟨min a.lo b.lo, max a.hi b.hi, (ne d).filter (·.ts.any (·.2 > 0)), ne u⟩

inductive Abs
  | top | bot
  | num (n : Num)
  | bool (b : Bool)
  | seq (len : Num) (el : Abs)
  | data (cs : List (Option (List Abs)))
  | back (α R F val len : Expr) (el : Abs)
  deriving BEq, Hashable, Inhabited

def Lin.msg (l : Lin) : MessageData := MessageData.joinSep (l.ts.map fun (s, x) => m!"{x}*{s}") "+" ++ m!"+{l.c}"
def Num.msg (n : Num) : MessageData := m!"{n.lo}..{n.hi}" ++ (match n.slo with | some l => m!" ≥{l.msg}" | none => "") ++
  (match n.shi with | some l => m!" ≤{l.msg}" | none => "")
partial def Abs.msg : Abs → MessageData
  | .top => "T" | .bot => "_" | .num n => n.msg | .bool b => m!"{b}"
  | .seq l e => m!"[{l.msg}: {e.msg}]"
  | .data cs => "(" ++ MessageData.joinSep (cs.map fun | none => "-" | some c => MessageData.joinSep (c.map Abs.msg) ", ") " | " ++ ")"
  | .back .. => "B"
instance : ToMessageData Abs := ⟨Abs.msg⟩
instance : ToMessageData Num := ⟨Num.msg⟩
instance : ToMessageData Lin := ⟨Lin.msg⟩

partial def Abs.mapNum {m} [Monad m] (f : Num → m Num) : Abs → m Abs
  | .num n => return .num (← f n)
  | .seq l e => return .seq (← f l) e
  | .data cs => return .data (← cs.mapM fun c => c.mapM fun c => c.mapM (Abs.mapNum f))
  | a => return a
def Abs.strip (a : Abs) : Abs := Id.run (a.mapNum fun n => pure n.strip)
partial def Abs.closed : Abs → Bool
  | .num n => n.slo.isNone && n.shi.isNone
  | .seq n e => n.slo.isNone && n.shi.isNone && e.closed
  | .data cs => cs.all (·.all (·.all Abs.closed))
  | .back .. => false
  | _ => true
partial def Abs.size : Abs → Nat
  | .seq _ e => 1 + e.size
  | .data cs => cs.foldl (fun n c => n + ((c.getD []).map Abs.size).sum) 1
  | .top => 0
  | _ => 1
partial def Abs.str : Abs → String
  | .top => "T" | .bot => "_" | .num n => s!"n{n.lo},{n.hi};" | .bool b => if b then "1" else "0"
  | .seq l e => s!"s{l.lo},{l.hi};{e.str}"
  | .data cs => "(" ++ "".intercalate (cs.map fun | none => "-" | some c => "[" ++ "".intercalate (c.map Abs.str) ++ "]") ++ ")"
  | .back .. => "B"
partial def Abs.parse : List Char → Abs × List Char
  | 'T' :: r => (.top, r) | '_' :: r => (.bot, r) | '1' :: r => (.bool true, r) | '0' :: r => (.bool false, r)
  | 'n' :: r => let (n, r) := num r; (.num n, r)
  | 's' :: r => let (n, r) := num r; let (e, r) := Abs.parse r; (.seq n e, r)
  | '(' :: r => alts r []
  | _ => (.top, [])
where
  num (r : List Char) : Num × List Char :=
    let a := r.takeWhile (· != ','); let r := r.drop (a.length + 1)
    let b := r.takeWhile (· != ';')
    (⟨(String.ofList a).toNat!, (String.ofList b).toNat!, none, none⟩, r.drop (b.length + 1))
  alts : List Char → List (Option (List Abs)) → Abs × List Char
    | '-' :: r, acc => alts r (none :: acc)
    | '[' :: r, acc => let (c, r) := items r []; alts r (some c :: acc)
    | r, acc => (.data acc.reverse, r.tail)
  items : List Char → List Abs → List Abs × List Char
    | ']' :: r, acc => (acc.reverse, r)
    | r, acc => let (a, r) := Abs.parse r; items r (a :: acc)

inductive Shape
  | atom | bool | state
  | num (t : Expr) (max : Nat)
  | seq (val : Name) (elem : Expr) (n : Option Expr)
  | ind (n : Name) (ls : List Level) (ps : Array Expr) (cs : Array (Name × Array Expr)) (struct : Bool)
  deriving Inhabited

initialize shapes : IO.Ref (Std.HashMap Expr Shape) ← IO.mkRef {}
initialize tys : IO.Ref (Std.HashMap Expr Expr) ← IO.mkRef {}
initialize lits : IO.Ref (Std.HashMap Nat Expr) ← IO.mkRef {}
initialize preds : IO.Ref (Std.HashMap (Expr × Abs) Name) ← IO.mkRef {}
initialize counter : IO.Ref Nat ← IO.mkRef 0

/-- The number that a scalar literal stands for. -/
def lit? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const (.str _ s) _ =>
    if (s == "ofNat" && e.getAppNumArgs == 2 && !e.isAppOf ``OfNat.ofNat) then e.appFn!.appArg!.nat?
    else if s == "ofInt" && e.getAppNumArgs == 2 then e.appFn!.appArg!.int?.bind fun i => if i ≥ 0 then some i.toNat else none
    else none
  | _ => none

partial def normTy (ty : Expr) : MetaM Expr := do
  if let some t := (← tys.get)[ty]? then return t
  let t ← if ty.isForall || ty.isSort then pure ty else do
    let t ← headType ty
    if t.isAppOf ``Aeneas.Std.Array then
      let n := t.appArg!
      let n ← match lit? n with
        | some k => do
          if let some e := (← lits.get)[k]? then pure e else lits.modify (·.insert k n); pure n
        | none => pure n
      pure (mkApp2 t.getAppFn (← normTy t.appFn!.appArg!) n)
    else if t.isAppOf ``Slice || t.isAppOf ``alloc.vec.Vec || t.isAppOf ``Prod || t.isAppOf ``Option || t.isAppOf ``core.result.Result || t.isAppOf `sylvanite_reduce.trie.Trie then
      pure (mkAppN t.getAppFn (← t.getAppArgs.mapM normTy))
    else if t.isApp && t.getAppFn.isConst && !t.isAppOf ``UScalar && !t.isAppOf ``IScalar then
      mkAppN t.getAppFn <$> t.getAppArgs.mapM fun n => match lit? n with
        | some k => do if let some e := (← lits.get)[k]? then pure e else lits.modify (·.insert k n); pure n
        | none => pure n
    else pure t
  tys.modify (·.insert ty t)
  return t

def shape (ty : Expr) : MetaM Shape := do
  if let some s := (← shapes.get)[ty]? then return s
  let t ← normTy ty
  let a := t.getAppArgs
  let go : MetaM Shape := do
    if t.isAppOf ``alloc.vec.Vec then return .seq ``alloc.vec.Vec.val a[0]! none
    if t.isAppOf ``Slice then return .seq ``Slice.val a[0]! none
    if t.isAppOf ``Aeneas.Std.Array then return .seq ``Aeneas.Std.Array.val a[0]! a[1]!
    if t.isAppOf `sylvanite_reduce.trie.Trie then return .seq `Sylvanite.Leak.Bound.vals a[0]! (some (mkConst ``Unit.unit))
    if t.isAppOf ``UScalar then
      let bits := ((← whnfD a[0]!).constName!.getString!.drop 1).toNat?.getD 64
      return .num (← whnfD a[0]!) (2 ^ bits - 1)
    if t.isAppOf ``IScalar then if (← whnfD a[0]!).isConstOf ``IScalarTy.I32 then return .num (mkConst ``IScalarTy.I32) (2 ^ 32 - 1)
    if t.isAppOf ``Bool then return .bool
    if t.isAppOf ``sylvanite_core.HashState.State || (t.isProj && t.projIdx! == 0) then return .state
    let .const n ls := t.getAppFn | return .atom
    if [``IScalar, ``Nat, ``Int, ``List, ``BitVec].contains n then return .atom
    let some (.inductInfo i) := (← getEnv).find? n | return .atom
    if i.isRec || i.numIndices > 0 then return .atom
    let cs ← i.ctors.toArray.mapM fun c => do
      forallTelescope (← inferType (mkAppN (mkConst c ls) a)) fun xs _ => do
        return (c, ← xs.mapM inferType)
    return .ind n ls a cs (isStructure (← getEnv) n || n == ``PUnit)
  let s ← go
  shapes.modify (·.insert ty s)
  return s

/-- Entries of this type are followed. -/
partial def tracked (ty : Expr) : MetaM Bool := do
  match ← shape ty with
  | .num t _ => return t.isConstOf ``UScalarTy.Usize
  | .seq _ e n => if n.isSome then tracked e else return true
  | .ind _ _ _ cs _ => cs.anyM (·.2.anyM tracked)
  | _ => return false

def conj (cs : Array Expr) : Expr :=
  if cs.isEmpty then mkConst ``True else cs.pop.foldr mkAnd cs.back!
def conjMk (cs ps : Array Expr) : Expr := Id.run do
  if cs.isEmpty then return mkConst ``True.intro
  let mut t := cs.back!; let mut p := ps.back!
  for i in (List.range (cs.size - 1)).reverse do
    p := mkApp4 (mkConst ``And.intro) cs[i]! t ps[i]! p; t := mkAnd cs[i]! t
  return p
def conjAll (cs : Array Expr) (h : Expr) : Array Expr := Id.run do
  let mut tails := #[]
  let mut t := cs.back!
  for i in (List.range (cs.size - 1)).reverse do
    tails := tails.push t; t := mkAnd cs[i]! t
  tails := tails.reverse
  let mut h := h; let mut r := #[]
  for i in [0:cs.size] do
    if i + 1 < cs.size then
      r := r.push (mkApp3 (mkConst ``And.left) cs[i]! tails[i]! h)
      h := mkApp3 (mkConst ``And.right) cs[i]! tails[i]! h
    else r := r.push h
  return r
def hint (h ty : Expr) : Expr := mkApp2 (mkConst ``id [0]) ty h

def withVars {n} [Monad n] [MonadControlT MetaM n] {α} [Inhabited α] (ts : Array Expr) (k : Array Expr → n α) : n α :=
  withLocalDeclsDND (ts.mapIdx fun i t => (Name.mkSimple s!"x{i}", t)) k

def cases (ty : Expr) (u : Level) (motive major : Expr) (k : Nat → Array Expr → Expr → MetaM Expr) : MetaM Expr := do
  let .ind n ls ps cs _ ← shape ty | throwError "cases {ty}"
  let ms ← cs.mapIdxM fun i (c, ts) => withVars ts fun xs => do
    mkLambdaFVars xs (← k i xs (mkAppN (mkAppN (mkConst c ls) ps) xs))
  return mkAppN (mkAppN (mkConst (n ++ `casesOn) (u :: ls)) ps) (#[motive, major] ++ ms)

def ctor? (e : Expr) : MetaM (Option (ConstructorVal × Array Expr)) := do
  let .const n _ := e.getAppFn | return none
  let some (.ctorInfo c) := (← getEnv).find? n | return none
  unless e.getAppNumArgs == c.numParams + c.numFields do return none
  return some (c, e.getAppArgs[c.numParams:])

def mkProj' (S : Name) (i : Nat) (s : Expr) : MetaM Expr := do
  if let some (_, xs) ← ctor? s then return xs[i]! else return .proj S i s

def fields (ty x : Expr) : MetaM (Array Expr) := do
  let .ind n _ _ cs _ ← shape ty | throwError "fields {ty}"
  cs[0]!.2.mapIdxM fun i _ => mkProj' n i x

def valOf (ty x : Expr) : MetaM Expr := do
  let .seq v e n ← shape ty | throwError "valOf {ty}"
  if v == `Sylvanite.Leak.Bound.vals then return mkApp2 (mkConst v) e x
  return mkAppN (mkConst v [0]) (#[e] ++ n.toArray ++ #[x])

/-- The parameters of every theorem of one command. -/
structure Glob where
  (gs : Array Expr) (wt : Expr) (hb : Option Expr) (lctx : LocalContext) (insts : LocalInstances)
  deriving Inhabited
initialize glob : IO.Ref Glob ← IO.mkRef default

/-- The number that the analysis follows for a scalar, a sequence or a hash state. -/
def leaf (ty x : Expr) : MetaM Expr := do
  match ← shape ty with
  | .num t _ =>
    if t.isConstOf ``IScalarTy.I32 then
      if let some k := lit? x then return mkNatLit (k + 2 ^ 31) else return mkApp (mkConst ``ioff) x
    if let some k := lit? x then return mkNatLit k
    if x.isAppOfArity ``Slice.len 2 || x.isAppOfArity ``alloc.vec.Vec.len 2 then
      let s := x.appArg!
      let sty ← inferType s
      let .seq _ e _ ← shape sty | unreachable!
      return mkApp2 (mkConst ``List.length [0]) e (← valOf sty s)
    if x.isConst then
      if let some v := (← getConstInfo x.constName!).value? then
        if let some k := lit? v then return mkNatLit k
    return mkApp2 (mkConst ``UScalar.val) t x
  | .seq _ e _ => return mkApp2 (mkConst ``List.length [0]) e (← valOf ty x)
  | .state =>
    let g ← glob.get
    let some hb := g.hb | throwError "no hasher bound"
    return mkApp (mkAppN (mkConst ``HB.sz) ((← inferType hb).getAppArgs.push hb)) x
  | _ => throwError "leaf {ty}"

/-- The value behind a leaf. -/
def unleaf (t : Expr) : Option Expr :=
  if t.isAppOfArity ``UScalar.val 2 || t.isAppOfArity ``ioff 1 || t.isAppOfArity ``HB.sz 5 then some t.appArg!
  else if t.isAppOfArity ``List.length 2 then some t.appArg!.appArg! else none

partial def canon (e : Expr) : MetaM Expr := do
  match e with
  | .mdata _ b => canon b
  | .proj S i s => mkProj' S i (← canon s)
  | .app .. =>
    let e := e.headBeta
    unless e.isApp do return ← canon e
    let f := e.getAppFn; let a := e.getAppArgs
    if let .const n _ := f then
      if n == ``OfNat.ofNat || (lit? e).isSome || n == ``Bound.Back then return e
      if n == ``UScalar.val && a.size == 2 then
        let x ← canon a[1]!
        return ← leaf (mkApp (mkConst ``UScalar) a[0]!) x
      if n == ``core.mem.replace && a.size == 3 then return ← canon (mkApp4 (mkConst ``Prod.mk [0, 0]) a[0]! a[0]! a[1]! a[2]!)
      if n == ``ioff && a.size == 1 then let x ← canon a[0]!; return ← leaf (← inferType x) x
      if n == ``IScalar.toNat && a.size == 2 then
        if let some k := lit? a[1]! then return mkNatLit k
      if n == ``List.length && a.size == 2 && [``Slice.val, ``alloc.vec.Vec.val, ``Aeneas.Std.Array.val].any a[1]!.isAppOf then
        let x ← canon a[1]!.appArg!
        return ← leaf (← inferType x) x
      if n == ``HB.sz && a.size == 5 then return mkApp e.appFn! (← canon a[4]!)
      if let some p ← getProjectionFnInfo? n then
        if !p.fromClass && p.numParams < a.size && n != ``HB.sz then
          let S := p.ctorName.getPrefix
          return ← canon (mkAppN (← mkProj' S p.i (← canon a[p.numParams]!)) a[p.numParams + 1:])
      if n == ``Aeneas.Std.Array.make then return e
      let info ← getFunInfoNArgs f a.size
      let a' ← (a.zip info.paramInfo).mapM fun (x, p) => if p.isExplicit && !p.hasFwdDeps && !p.isProp then canon x else pure x
      return mkAppN f a'
    return mkAppN (← if f.isProj then canon f else pure f) (← a.mapM canon)
  | .forallE n d b i => if b.hasLooseBVars then return e else return .forallE n (← canon d) (← canon b) i
  | .letE _ _ v b _ => canon (b.instantiate1 v)
  | _ => return e

def maxOf (ty : Expr) : MetaM Nat := do
  match ← shape ty with | .num _ m => return m | .state => return 2 ^ 200 | _ => return big

def numProps (t : Expr) (n : Num) (mx : Nat) : Array Expr := Id.run do
  let mut r := #[]
  if n.lo == n.hi then r := r.push (mkNatEq t (mkNatLit n.lo)) else
    if n.lo > 0 then r := r.push (mkNatLE (mkNatLit n.lo) t)
    if n.hi < mx then r := r.push (mkNatLE t (mkNatLit n.hi))
  match n.slo, n.shi with
  | some a, some b =>
    if a == b then r := r.push (mkNatEq (a.plusNeg t) a.expr)
    else r := (r.push (mkNatLE a.expr (a.plusNeg t))).push (mkNatLE (b.plusNeg t) b.expr)
  | some a, none => r := r.push (mkNatLE a.expr (a.plusNeg t))
  | none, some b => r := r.push (mkNatLE (b.plusNeg t) b.expr)
  | _, _ => pure ()
  return r

def small (ty : Expr) : MetaM Bool := do
  match ← shape ty with | .num t _ => return t.isConstOf ``UScalarTy.Usize || t.isConstOf ``UScalarTy.U32 | _ => return true

def topNum (ty : Expr) : MetaM Num := do
  if let .seq _ _ (some n) ← shape ty then
    if let some k := lit? n then return .const k
  return ⟨0, ← maxOf ty, none, none⟩

/-- One level of structure. -/
def expand (ty : Expr) (a : Abs) : MetaM Abs := do
  unless a == .top do return a
  match ← shape ty with
  | .num .. | .state => return .num (← topNum ty)
  | .seq .. => return .seq (← topNum ty) .top
  | .ind _ _ _ cs _ => return .data (cs.toList.map fun c => some (c.2.toList.map fun _ => .top))
  | _ => return a

partial def norm (ty : Expr) (a : Abs) : MetaM Abs := do
  match a with
  | .num n => return if n == (← topNum ty) then .top else a
  | .seq l e =>
    let .seq _ et n ← shape ty | throwError "norm {ty}"
    let e ← if ← tracked et then norm et e else pure .top
    let l ← if n.isSome then topNum ty else pure l
    return if e == .top && l == (← topNum ty) then .top else .seq l e
  | .data cs =>
    let .ind _ _ _ ts st ← shape ty | throwError "norm {ty}"
    let cs ← (cs.zip ts.toList).mapM fun (c, t) => do
      let some c := c | return none
      let c ← (c.zip t.2.toList).mapM fun (x, t) => norm t x
      return if c.contains .bot then none else some c
    if cs.all (·.isNone) then return .bot
    let _ := st
    return if cs.all (fun c => c.isSome && c.get!.all (· == .top)) then .top else .data cs
  | _ => return a

partial def join (ty : Expr) (a b : Abs) : MetaM Abs := do
  if a == b || b == .bot then return a
  if a == .bot then return b
  if a == .top || b == .top then return .top
  match a, b, ← shape ty with
  | .num x, .num y, _ => norm ty (.num (x.join y))
  | .bool _, .bool _, _ => return .top
  | .seq l x, .seq m y, .seq _ e _ => norm ty (.seq (l.join m) (← join e x y))
  | .data x, .data y, .ind _ _ _ ts _ =>
    norm ty (.data (← (x.zip (y.zip ts.toList)).mapM fun (x, y, t) => match x, y with
      | some x, some y => some <$> (x.zip (y.zip t.2.toList)).mapM fun (x, y, t) => join t x y
      | some x, none => pure (some x)
      | none, y => pure y))
  | _, _, _ => throwError "cannot join {a} and {b} at {ty}"

/-- Maps the numbers at the leaves of x that lie on paths of structure fields. -/
partial def mapLeaves {m} [Monad m] [MonadLiftT MetaM m] (ty x : Expr) (a : Abs) (all : Bool)
    (f : Expr → Expr → Num → m Num) : m Abs := do
  let sh : Shape ← (shape ty : MetaM _)
  let a ← if all then (expand ty a : MetaM _) else pure a
  match a, sh with
  | .num n, _ => return .num (← f ty (← (leaf ty x : MetaM _)) n)
  | .seq n e, .seq _ _ none => return .seq (← f ty (← (leaf ty x : MetaM _)) n) e
  | .data [some c], .ind _ _ _ ts true =>
    let xs ← (fields ty x : MetaM _)
    return .data [some (← (c.zip (xs.toList.zip ts[0]!.2.toList)).mapM fun (a, x, t) => mapLeaves t x a all f)]
  | .data cs, .ind _ _ _ ts false =>
    if all then return a
    let some (c, xs) ← (ctor? x : MetaM _) | return a
    let some (some alt) := cs[c.cidx]? | return a
    return .data (cs.set c.cidx (some (← (alt.zip (xs.toList.zip ts[c.cidx]!.2.toList)).mapM fun (a, x, t) => mapLeaves t x a all f)))
  | _, _ => return a

def stripSelf (ty x : Expr) (a : Abs) : MetaM Abs := do
  if a.closed then return a
  norm ty (← mapLeaves ty x a false fun _ t n => do
    let s := some (Lin.self t)
    return { n with slo := if n.slo == s then none else n.slo, shi := if n.shi == s then none else n.shi })

def fresh (s : Name) : MetaM Name := do
  counter.modify (· + 1)
  return (← getMainModule).replacePrefix `Sylvanite.Proof `Sylvanite ++ s ++ Name.mkSimple s!"n{← counter.get}"

mutual
partial def pred (ty : Expr) (a : Abs) : MetaM Expr := do
  if a matches .data _ && a.closed && a.size > 3 then
    let gs := (← glob.get).gs
    let key := ((← normTy ty).abstract gs, a)
    if let some n := (← preds.get)[key]? then return mkAppN (mkConst n) gs
    let v ← withLocalDeclD `z ty fun z => do mkLambdaFVars (gs.push z) (← unfolded ty a z)
    let nm ← fresh `pred
    addDecl <| .defnDecl <| mkDefinitionValEx nm [] (← inferType v) v .«abbrev» .safe [nm]
    addDecl <| .defnDecl <| mkDefinitionValEx (nm ++ `abs) [] (mkConst ``String) (mkStrLit a.str) .«abbrev» .safe [nm ++ `abs]
    preds.modify (·.insert key nm)
    return mkAppN (mkConst nm) gs
  withLocalDeclD `z ty fun z => do mkLambdaFVars #[z] (← unfolded ty a z)

partial def predAt (ty : Expr) (a : Abs) (x : Expr) : MetaM Expr := do
  if a matches .data _ && a.closed && a.size > 3 then return mkApp (← pred ty a) x
  unfolded ty a x

/-- The conjuncts for fields with values xs. -/
partial def comps (ts : Array Expr) (c : List Abs) (xs : Array Expr) : MetaM (Array Expr) :=
  (c.toArray.zip (ts.zip xs)).filterMapM fun (a, t, x) => if a == .top then pure none else some <$> predAt t a x

partial def seqProps (ty : Expr) (l : Num) (e : Abs) (x : Expr) : MetaM (Array Expr × Option Expr) := do
  let .seq _ et n ← shape ty | throwError "seq {ty}"
  let t ← leaf ty x
  let ps := if n.isSome then #[] else numProps t l big
  if e == .top then return (ps, none)
  return (ps, some (mkApp3 (mkConst ``All) et (← pred et e) (← valOf ty x)))

partial def unfolded (ty : Expr) (a : Abs) (x : Expr) : MetaM Expr := do
  match a with
  | .top => return mkConst ``True
  | .bot => return mkConst ``False
  | .num n => return conj (numProps (← leaf ty x) n (← maxOf ty))
  | .bool b => mkEq x (toExpr b)
  | .seq l e => let (ps, al) ← seqProps ty l e x; return conj (ps ++ al.toArray)
  | .back α R F val len _ => return mkAppN (mkConst ``Bound.Back) #[α, ty.bindingDomain!, ty.bindingBody!, R, F, val, len, x]
  | .data cs =>
    let .ind _ _ _ ts st ← shape ty | throwError "pred {ty}"
    if st then return conj (← comps ts[0]!.2 cs[0]!.get! (← fields ty x))
    let alt (i : Nat) (xs : Array Expr) : MetaM Expr := match cs[i]! with
      | none => pure (mkConst ``False)
      | some c => conj <$> comps ts[i]!.2 c xs
    if let some (c, xs) ← ctor? x then return ← alt c.cidx xs
    cases ty 1 (mkLambda `x .default ty (mkSort 0)) x fun i xs _ => alt i xs
end

end Sylvanite.Leak.Bound.An
