import Meta.Instrument
import Sylvanite.Spec.Traced.Pair
/-! Untrusted. Secrecy labels, their relations and the proofs that one implies another. -/
open Lean Meta Aeneas.Std

namespace Sylvanite.Leak.Check
open Instrument

inductive Lab
  | pub | top | bot | hole
  | seq (l : Lab)
  | data (cs : List (List Lab))
  | back (F G α : Expr) (l : Lab)
  | opq (n : Name)
  deriving BEq, Hashable, Inhabited, Repr

partial def Lab.str : Lab → String
  | .pub => "P" | .top => "S" | .bot => "_" | .hole => "?"
  | .seq l => s!"[{l.str}]"
  | .data cs => "(" ++ "|".intercalate (cs.map fun c => "".intercalate (c.map Lab.str)) ++ ")"
  | .back .. => "B" | .opq _ => "H"
instance : ToMessageData Lab := ⟨fun l => l.str⟩

inductive Shape
  | atom
  | seq (r : Name) (elem : Expr) (n : Option Expr)
  | ind (n : Name) (ls : List Level) (ps : Array Expr) (cs : Array (Name × Array Expr)) (struct : Bool)
  deriving Inhabited

structure Memo where
  rels : Std.HashMap (Expr × Lab) Expr := {}
  les : Std.HashMap (Expr × Lab × Lab) Expr := {}
  thms : Std.HashMap (Name × Array (Expr × Expr) × Array Lab) (Name × Lab) := {}
  n : Nat := 0
  deriving Inhabited

inductive Entry
  | rel (k : Expr × Lab) (v : Expr) | le (k : Expr × Lab × Lab) (v : Expr)
  | thm (k : Name × Array (Expr × Expr) × Array Lab) (v : Name × Lab)

def Memo.add (m : Memo) : Entry → Memo
  | .rel k v => { m with rels := m.rels.insert k v, n := m.n + 1 }
  | .le k v => { m with les := m.les.insert k v, n := m.n + 1 }
  | .thm k v => { m with thms := m.thms.insert k v, n := m.n + 1 }

initialize memo : IO.Ref Memo ← IO.mkRef {}
initialize shapes : IO.Ref (Std.HashMap Expr Shape) ← IO.mkRef {}

def fresh (s : Name) : MetaM Name := do
  return (← getMainModule).replacePrefix `Sylvanite.Proof `Sylvanite ++ s ++ Name.mkSimple s!"n{(← memo.get).n}"

def shape (ty : Expr) : MetaM Shape := do
  if let some s := (← shapes.get)[ty]? then return s
  let t ← headType ty
  let a := t.getAppArgs
  let go : MetaM Shape := do
    if t.isAppOf ``alloc.vec.Vec then return .seq ``RVec a[0]! none
    if t.isAppOf ``Slice then return .seq ``RSlice a[0]! none
    if t.isAppOf ``Aeneas.Std.Array then return .seq ``RArr a[0]! a[1]!
    let .const n ls := t.getAppFn | return .atom
    if [``UScalar, ``IScalar, ``Bool, ``Nat, ``Int, ``List, ``BitVec, ``Ev].contains n then return .atom
    let some (.inductInfo i) := (← getEnv).find? n | return .atom
    if i.isRec || i.numIndices > 0 then return .atom
    let cs ← i.ctors.toArray.mapM fun c => do
      forallTelescope (← inferType (mkAppN (mkConst c ls) a)) fun xs _ => do
        let ts ← xs.mapM inferType
        if ts.any (·.hasAnyFVar fun f => xs.contains (.fvar f)) then throwError "dependent fields in {t}"
        return (c, ts)
    return .ind n ls a cs (isStructure (← getEnv) n)
  let s ← go
  unless ty.hasFVar do shapes.modify (·.insert ty s)
  return s

/-- The type holds no vector, slice or function. Atoms (`shape`), lists and recursive types among them, are not opened. -/
partial def flat (ty : Expr) : MetaM Bool := do
  match ← shape ty with
  | .atom => return !ty.isForall
  | .seq _ e n => if n.isSome then flat e else return false
  | .ind _ _ _ cs _ => cs.allM (·.2.allM flat)

partial def norm (ty : Expr) : Lab → MetaM Lab
  | .seq l => do
    let .seq _ e n ← shape ty | throwError "norm seq {ty}"
    let l ← norm e l
    if l == .pub || l == .bot then return .pub
    if l == .top && n.isSome then return .top
    return .seq l
  | .data cs => do
    let .ind _ _ _ ts st ← shape ty | throwError "norm data {ty}"
    let cs ← (cs.zip ts.toList).mapM fun (c, t) => (c.zip t.2.toList).mapM fun (l, t) => norm t l
    if cs.all (·.all (· == .pub)) then return .pub
    if st && cs.all (·.all (· == .top)) then return .top
    return .data cs
  | l => return l

/-- One level of structure of a label. -/
def expand (ty : Expr) (l : Lab) : MetaM Lab := do
  unless l == .pub || l == .top || l == .bot do return l
  match ← shape ty with
  | .atom => return l
  | .seq _ _ n => return if l == .top && n.isNone then l else .seq l
  | .ind _ _ _ cs st => return if l == .top && !st then l else .data (cs.toList.map (·.2.toList.map fun _ => l))

partial def join (ty : Expr) (a b : Lab) : MetaM Lab := do
  if a == b || b == .bot then return a
  if a == .bot then return b
  if a == .top || b == .top then return .top
  if let (.pub, .opq _) := (a, b) then return b
  if let (.opq _, .pub) := (a, b) then return a
  match ← expand ty a, ← expand ty b, ← shape ty with
  | .seq x, .seq y, .seq _ e _ => norm ty (.seq (← join e x y))
  | .data x, .data y, .ind _ _ _ ts _ =>
    norm ty (.data (← (x.zip (y.zip ts.toList)).mapM fun (x, y, t) =>
      (x.zip (y.zip t.2.toList)).mapM fun (x, y, t) => join t x y))
  | _, _, _ => throwError "cannot join {a} and {b} at {ty}"

def conj (cs : Array Expr) : Expr :=
  if cs.isEmpty then mkConst ``True else cs.pop.foldr mkAnd cs.back!
def conjMk (cs ps : Array Expr) : Expr := Id.run do
  if cs.isEmpty then return mkConst ``True.intro
  let mut t := cs.back!; let mut p := ps.back!
  for i in (List.range (cs.size - 1)).reverse do
    p := mkApp4 (mkConst ``And.intro) cs[i]! t ps[i]! p; t := mkAnd cs[i]! t
  return p
def conjGet (cs : Array Expr) (i : Nat) (h : Expr) : Expr := Id.run do
  let mut h := h
  for j in [0:i] do h := mkApp3 (mkConst ``And.right) cs[j]! (conj cs[j+1:]) h
  if i + 1 < cs.size then h := mkApp3 (mkConst ``And.left) cs[i]! (conj cs[i+1:]) h
  return h

def withVars {n} [Monad n] [MonadControlT MetaM n] {α} [Inhabited α] (ts : Array Expr) (k : Array Expr → n α) : n α :=
  withLocalDeclsDND (ts.mapIdx fun i t => (Name.mkSimple s!"x{i}", t)) k

/-- casesOn with a motive into the sort of level u. -/
def cases (ty : Expr) (u : Level) (motive major : Expr) (k : Nat → Array Expr → Expr → MetaM Expr) : MetaM Expr := do
  let .ind n ls ps cs _ ← shape ty | throwError "cases {ty}"
  let ms ← cs.mapIdxM fun i (c, ts) => withVars ts fun xs => do
    mkLambdaFVars xs (← k i xs (mkAppN (mkAppN (mkConst c ls) ps) xs))
  return mkAppN (mkAppN (mkConst (n ++ `casesOn) (u :: ls)) ps) (#[motive, major] ++ ms)

def lvl (ty : Expr) : MetaM Level := getLevel ty

partial def rel (ty : Expr) (l : Lab) : MetaM Expr := do
  match l with
  | .pub => return mkApp (mkConst ``Eq [1]) ty
  | .top => return mkApp (mkConst ``Top) ty
  | .bot => return mkApp (mkConst ``Bot) ty
  | .hole => throwError "hole"
  | .opq n =>
    let p := (ty.find? (·.isFVar)).get!
    let r := mkApp (mkConst n) (if (← inferType p).isConstOf `Sylvanite.Leak.PairF then mkApp (mkConst `Sylvanite.Leak.PairF.toPair) p else p)
    if n.getPrefix == ``Pair then return r else mkAppOptM ``On #[ty, none, r]
  | .back F G α l => return mkAppN (mkConst ``Back) #[α, ty.bindingDomain!, ty.bindingBody!, F, G, ← rel α l]
  | .seq l =>
    let .seq r e n ← shape ty | throwError "rel seq {ty}"
    return mkAppN (mkConst r) (#[e] ++ n.toArray ++ #[← rel e l])
  | .data cs =>
    let .ind n _ ps ts st ← shape ty | throwError "rel data {ty}"
    if n == ``Prod then return mkAppN (mkConst ``RProd) (ps ++ #[← rel ps[0]! (cs[0]!)[0]!, ← rel ps[1]! (cs[0]!)[1]!])
    if n == ``Option then return mkAppN (mkConst ``ROpt) (ps ++ #[← rel ps[0]! (cs[1]!)[0]!])
    if n == ``core.result.Result then
      return mkAppN (mkConst ``RRes) (ps ++ #[← rel ps[0]! (cs[0]!)[0]!, ← rel ps[1]! (cs[1]!)[0]!])
    if n == ``core.ops.control_flow.ControlFlow then
      return mkAppN (mkConst ``RFlow) (ps ++ #[← rel ps[0]! (cs[1]!)[0]!, ← rel ps[1]! (cs[0]!)[0]!])
    if n == ``ControlFlow then return mkAppN (mkConst ``RCF) (ps ++ #[← rel ps[0]! (cs[0]!)[0]!, ← rel ps[1]! (cs[1]!)[0]!])
    if let some r := (← memo.get).rels[(ty, l)]? then return r
    let comps (i : Nat) (xs ys : Array Expr) : MetaM Expr := do
      return conj (← ts[i]!.2.mapIdxM fun j t => return mkApp2 (← rel t (cs[i]!)[j]!) xs[j]! ys[j]!)
    let v ← withVars #[ty, ty] fun ab => do
      let m := mkLambda `x .default ty (mkSort 0)
      mkLambdaFVars ab (← if st then
        comps 0 (ts[0]!.2.mapIdx fun j _ => .proj n j ab[0]!) (ts[0]!.2.mapIdx fun j _ => .proj n j ab[1]!)
      else cases ty 1 m ab[0]! fun i xs _ => cases ty 1 m ab[1]! fun j ys _ =>
        if i == j then comps i xs ys else pure (mkConst ``False))
    if v.hasFVar then return v
    let nm ← fresh `rel
    addDecl <| .defnDecl <| mkDefinitionValEx nm [] (← inferType v) v .«abbrev» .safe [nm]
    memo.modify (Memo.add · (.rel (ty, l) (mkConst nm)))
    return mkConst nm

/-- The parts of the relation of constructor i on fields xs, ys. -/
def comps (ty : Expr) (cs : List (List Lab)) (i : Nat) (xs ys : Array Expr) : MetaM (Array Expr) := do
  let .ind _ _ _ ts _ ← shape ty | throwError "comps {ty}"
  ts[i]!.2.mapIdxM fun j t => return mkApp2 (← rel t (cs[i]!)[j]!) xs[j]! ys[j]!

def fields (ty a : Expr) : MetaM (Array Expr) := do
  let .ind n _ _ ts _ ← shape ty | throwError "fields {ty}"
  return ts[0]!.2.mapIdx fun j _ => .proj n j a

/-- A proof of ∀ a b, rel a b → P a b from one for each constructor. -/
def elimRel (ty : Expr) (cs : List (List Lab)) (P : Expr)
    (k : Nat → Array Expr → Array Expr → Expr → MetaM Expr) : MetaM Expr := do
  let R ← rel ty (.data cs)
  withVars #[ty, ty] fun ab => do
    let m (a b : Expr) := mkForall `h .default (mkApp2 R a b) (mkApp2 P a b)
    let c ← cases ty 0 (← mkLambdaFVars #[ab[0]!] (m ab[0]! ab[1]!)) ab[0]! fun i xs a => do
      cases ty 0 (← mkLambdaFVars #[ab[1]!] (m a ab[1]!)) ab[1]! fun j ys b =>
        withLocalDeclD `h (mkApp2 R a b) fun h => do
          mkLambdaFVars #[h] (← if i == j then k i xs ys h
            else pure (mkApp2 (mkConst ``False.elim [0]) (mkApp2 P a b) h))
    mkLambdaFVars ab c

def congrN (f : Expr) (hs : Array Expr) : MetaM Expr := do
  hs.foldlM (fun p h => mkCongr p h) (← mkEqRefl f)

/-- A proof of ∀ a b, rel l a b → rel l' a b. -/
partial def le (ty : Expr) (l l' : Lab) : MetaM Expr := do
  if let some r := (← memo.get).les[(ty, l, l')]? then return r
  let R ← rel ty l; let R' ← rel ty l'
  let lam (k : Expr → Expr → Expr → MetaM Expr) : MetaM Expr := withVars #[ty, ty] fun ab =>
    withLocalDeclD `h (mkApp2 R ab[0]! ab[1]!) fun h => do mkLambdaFVars (ab.push h) (← k ab[0]! ab[1]! h)
  let go : MetaM Expr := do
    if l == l' then return ← lam fun _ _ h => pure h
    if l' == .top then return ← lam fun _ _ _ => pure (mkConst ``True.intro)
    if l == .bot then return ← lam fun a b h => pure (mkApp2 (mkConst ``False.elim [0]) (mkApp2 R' a b) h)
    if l == .pub && R'.isAppOf ``On then return ← lam fun _ _ h => mkCongrArg R'.appArg! h
    match ← expand ty l, ← expand ty l', ← shape ty with
    | .seq x, .seq y, .seq r e n => lam fun a b h => do
      let c (s : Name) := mkConst (r ++ s)
      let h := if l == .pub then mkAppN (c `ofEq) (#[e] ++ n.toArray ++ #[a, b, h])
        else if l == .top then mkAppN (c `ofTop) (#[e] ++ n.toArray ++ #[a, b, h]) else h
      let h := mkAppN (c `mono) (#[e, ← rel e x, ← rel e y] ++ n.toArray ++ #[← le e x y, a, b, h])
      return if l' == .pub then mkAppN (c `toEq) (#[e] ++ n.toArray ++ #[a, b, h]) else h
    | .data x, .data y, .ind _ ls ps ts st =>
      let fin (i : Nat) (xs ys : Array Expr) (get : Nat → MetaM Expr) : MetaM Expr := do
        let hs ← ts[i]!.2.mapIdxM fun j t => return mkApp3 (← le t (x[i]!)[j]! (y[i]!)[j]!) xs[j]! ys[j]! (← get j)
        if l' == .pub then
          let hs ← hs.mapIdxM fun j h => do mkExpectedTypeHint h (← mkEq xs[j]! ys[j]!)
          congrN (mkAppN (mkConst ts[i]!.1 ls) ps) hs
        else return conjMk (← comps ty y i xs ys) hs
      if st then lam fun a b h => do
        let xs ← fields ty a; let ys ← fields ty b
        fin 0 xs ys fun j => do
          if l == .top then return mkConst ``True.intro
          if l == .pub then return ← mkCongrArg (← mkLambdaFVars #[a] xs[j]!) h
          return conjGet (← comps ty x 0 xs ys) j h
      else if l == .pub then lam fun a b h => do
        let r ← cases ty 0 (← mkLambdaFVars #[a] (mkApp2 R' a a)) a fun i xs _ => fin i xs xs fun j => mkEqRefl xs[j]!
        return mkAppN (mkConst ``Eq.ndrec [0, 1]) #[ty, a, mkApp R' a, r, b, h]
      else elimRel ty x R' fun i xs ys h => fin i xs ys fun j => return conjGet (← comps ty x i xs ys) j h
    | _, _, _ => throwError "secret where public is needed: {l} is not below {l'} at {ty}"
  let v ← go
  let t ← withVars #[ty, ty] fun ab => mkForallFVars ab (mkForall `h .default (mkApp2 R ab[0]! ab[1]!) (mkApp2 R' ab[0]! ab[1]!))
  if v.hasFVar || t.hasFVar then return ← mkExpectedTypeHint v t
  let nm ← fresh `le
  addDecl <| .thmDecl { toConstantVal := ⟨nm, [], t⟩, value := v }
  memo.modify (Memo.add · (.le (ty, l, l') (mkConst nm)))
  return mkConst nm

def coerce (ty : Expr) (l l' : Lab) (a b h : Expr) : MetaM Expr := do
  if l == l' then return h else return mkApp3 (← le ty l l') a b h

/-- The label of a relation; R stands for the hole. -/
partial def parse (R : Option Expr) (e : Expr) : MetaM Lab := do
  let e := e.headBeta
  if some e == R then return .hole
  let a := e.getAppArgs
  let .const n _ := e.getAppFn | throwError "not a relation: {e}"
  if n == ``Eq then return .pub
  if n == ``Top then return .top
  if n == ``Bot then return .bot
  if n == ``RVec || n == ``RSlice || n == ``RArr then return .seq (← parse R a.back!)
  if n == ``RId then return ← parse R a.back!
  if n == ``RSlice2 then let l := Lab.seq (← parse R a.back!); return .data [[l, l]]
  if n == ``RProd then return .data [[← parse R a[2]!, ← parse R a[3]!]]
  if n == ``ROpt then return .data [[], [← parse R a[1]!]]
  if n == ``Pair.RS || n == ``Pair.RR then return .opq n
  if n == ``On then return .opq a[2]!.getAppFn.constName!
  if n == ``RRes then return .data [[← parse R a[2]!], [← parse R a[3]!]]
  if n == ``RFlow then return .data [[← parse R a[3]!], [← parse R a[2]!]]
  if n == ``Back then return .back a[3]! a[4]! a[0]! (← parse R a[5]!)
  throwError "not a relation: {e}"

partial def Lab.fill (x : Lab) : Lab → Lab
  | .hole => x
  | .seq l => .seq (x.fill l)
  | .data cs => .data (cs.map (·.map x.fill))
  | .back F G α l => .back F G α (x.fill l)
  | l => l

/-- The least label for the hole (of type α) under which pat covers l. -/
partial def holes (α ty : Expr) (pat l : Lab) : MetaM Lab := do
  match pat, ← expand ty l, ← shape ty with
  | .hole, _, _ => return l
  | .seq p, .seq x, .seq _ e _ => holes α e p x
  | .data p, .data x, .ind _ _ _ ts _ =>
    let mut r := Lab.bot
    for (p, x, t) in p.zip (x.zip ts.toList) do
      for (p, x, t) in p.zip (x.zip t.2.toList) do r ← join α r (← holes α t p x)
    return r
  | _, _, _ => return .bot

end Sylvanite.Leak.Check
