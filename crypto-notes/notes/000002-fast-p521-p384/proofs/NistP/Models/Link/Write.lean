import Lean
/-!
# Values as terms

A value that compiled code has computed is written as a term of constructors.  Equal values are kept once and get one term;
large parts become definitions.  Nothing here is trusted: the terms appear in statements that the kernel checks.
(After `NistP.Kernel.Quote`, for values without proofs.)
-/
namespace NistP.Link.Write
open Lean Meta

abbrev Obj := NonScalar

/-- For each constructor its application to the parameters and the types of its fields; code that takes a value apart. -/
structure Shape where
  ctors : Array (Expr × Array Expr)
  split : Obj → Nat × List Obj

instance : Inhabited Shape := ⟨⟨#[], fun _ => (0, [])⟩⟩

structure Store where
  shared : ShareCommon.State.{0} ShareCommon.objectFactory := default
  shapes : Std.HashMap Expr Shape := {}
  /-- by address and type: the term, and its nodes that are not behind a definition -/
  seen : Std.HashMap (USize × Expr) (Expr × Nat) := {}
  values : NameMap Obj := {}
  /-- evaluations that have been checked -/
  checked : Std.HashMap Expr Expr := {}
  count : Nat := 0
  deriving Inhabited

initialize saved : IO.Ref Store ← IO.mkRef {}

abbrev M := ReaderT (IO.Ref Store) MetaM

def M.run {α : Type} (x : M α) : MetaM α := do
  let r ← IO.mkRef (← saved.swap {})
  let h ← IO.getNumHeartbeats
  try withTheReader Core.Context ({ · with maxHeartbeats := 0 }) (x r)
  finally saved.set (← r.swap {}); IO.setNumHeartbeats h

def scope : Name := `_link

def freshName (s : String) : M Name := do
  let base := scope ++ (← getMainModule)
  repeat
    let k ← (← read).modifyGet fun st => (st.count, { st with count := st.count + 1 })
    let n := base ++ Name.mkSimple (s ++ toString k)
    unless (← getEnv).contains n do return n
  unreachable!

def pick (a : Array Obj) (i : Nat) : Obj := a[i]!

def cast (a b x : Expr) : MetaM Expr := return mkApp3 (mkConst ``unsafeCast [← getLevel a, ← getLevel b]) a b x

unsafe def share {α : Type} (x : α) : M α := do
  (← read).modifyGet fun st =>
    let (y, s) := st.shared.shareCommon x
    (y, { st with shared := s })

/-- The value of a closed term, by compiled code. -/
unsafe def eval (α : Type) (e : Expr) : M α := do
  let vals := (← (← read).get).values
  let cs := e.getUsedConstants.filter vals.contains
  let obj := mkConst ``NonScalar
  let arr := mkApp (mkConst ``Array [0]) obj
  let f ← withLocalDeclD `a arr fun a => do
    let subs ← cs.mapIdxM fun i c => do cast obj (← getConstInfo c).type (mkApp2 (mkConst ``pick) a (mkRawNatLit i))
    mkLambdaFVars #[a] (← cast (← inferType e) obj (e.replace fun | .const c _ => (cs.idxOf? c).map (subs[·]!) | _ => none))
  let g ← evalExpr (Array Obj → Obj) (← mkArrow arr obj) f (safety := .unsafe) (checkMeta := false)
  unsafeCast <$> share (g (cs.map fun c => (vals.find? c).get!))

unsafe def shapeOf (ty : Expr) : M Shape := do
  if let some s := (← (← read).get).shapes[ty]? then return s
  let .const n us := ty.getAppFn | throwError m!"cannot write out values of type {ty}"
  let i ← getConstInfoInduct n
  let ps := ty.getAppArgs
  let obj := mkConst ``NonScalar
  let list := mkApp (mkConst ``List [0]) obj
  let res := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) list
  let mut ctors := #[]
  let mut alts := #[]
  for c in i.ctors, k in [0:i.ctors.length] do
    let (ts, alt) ← forallTelescope (← instantiateForall (← inferType (mkConst c us)) ps) fun xs _ => do
      let ts ← xs.mapM fun x => do whnfD (← inferType x)
      let l ← mkListLit obj (← (xs.zip ts).toList.mapM fun (x, t) => cast t obj x)
      return (ts, ← mkLambdaFVars xs (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) list (mkRawNatLit k) l))
    ctors := ctors.push (mkAppN (mkConst c us) ps, ts)
    alts := alts.push alt
  let e ← withLocalDeclD `x ty fun x =>
    mkLambdaFVars #[x] (mkAppN (mkApp2 (mkAppN (mkConst (mkCasesOnName n) (1 :: us)) ps) (.lam `x ty res .default) x) alts)
  let s : Shape := ⟨ctors, ← evalExpr (Obj → Nat × List Obj) (← mkArrow ty res) e (safety := .unsafe)⟩
  (← read).modify fun st => { st with shapes := st.shapes.insert ty s }
  return s

unsafe def isBoxed (o : Obj) : Bool := ptrAddrUnsafe o % 2 == 1

unsafe def name (ty e : Expr) (o : Obj) : M Expr := do
  let name ← freshName (toString 'v')
  addDecl <| .defnDecl { name, levelParams := [], type := ty, value := e, hints := .abbrev, safety := .safe }
  modifyEnv (addNoncomputable · name)
  (← read).modify fun st =>
    { st with values := st.values.insert name o, seen := st.seen.insert (ptrAddrUnsafe o, ty) (mkConst name, 1) }
  return mkConst name

/-- The term and its number of nodes; `ty` is in normal form, `o` is shared. -/
unsafe def quote (ty : Expr) (o : Obj) : M (Expr × Nat) := do
  if ty.isConstOf ``Nat then return (mkRawNatLit (unsafeCast o), 1)
  if ty.isConstOf ``Int then
    return match (unsafeCast o : Int) with
      | .ofNat n => (mkApp (mkConst ``Int.ofNat) (mkRawNatLit n), 1)
      | .negSucc n => (mkApp (mkConst ``Int.negSucc) (mkRawNatLit n), 1)
  let s ← shapeOf ty
  -- along the last field, as long as it has the same type
  let mut spine : Array (Obj × Expr × Nat) := #[]
  let mut cur := o
  let mut acc : Option (Expr × Nat) := none
  repeat
    if let some r := (← (← read).get).seen[(ptrAddrUnsafe cur, ty)]? then
      if !r.1.isConst || (← getEnv).contains r.1.constName! then acc := some r; break
    let (k, fs) := s.split cur
    let (f, ts) := s.ctors[k]!
    let more := ts.back? == some ty
    let mut e := f
    let mut n := 1
    for x in fs, t in (if more then ts.pop else ts) do
      let (a, m) ← quote t x
      e := mkApp e a; n := n + m
    spine := spine.push (cur, e, n)
    if more then cur := fs.getLast! else break
  for (x, e, n) in spine.reverse do
    let (e, n) := match acc with
      | some (r, m) => (mkApp e r, n + m)
      | none => (e, n)
    if n ≥ 300 then acc := some (← name ty e x, 1) else
    (← read).modify fun st => { st with seen := st.seen.insert (ptrAddrUnsafe x, ty) (e, n) }
    acc := some (e, n)
  return acc.get!

/-- The value as a constant, or as a literal. -/
unsafe def write {α : Type} (ty : Expr) (x : α) : M Expr := do
  let o : Obj := unsafeCast (← share x)
  let ty ← whnfD ty
  let (e, _) ← quote ty o
  if e.isConst || e.isLit || isBoxed o then pure e else name ty e o

end NistP.Link.Write
