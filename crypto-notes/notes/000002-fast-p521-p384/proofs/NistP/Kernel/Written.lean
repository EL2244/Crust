import Isa.Kernel.Eval
import NistP.Kernel.Ours
import NistP.Edge.Core
/-!
# Values that are computed while Lean elaborates

`written% e` is a constant whose value is that of the closed term `e`, written out in constructors and literals; `written x : T := e`
names it, and `written compiled x : T := e` also gives it code.  Statements speak of the constant, so that no reader of texts is in them.
That the constant is the value of `e` rests on Lean's compiler; `scripts/Again.lean.txt` computes such terms again, by compiled code too, and compares.
Functions and data of programs are shared with those that imported modules have written.
-/
namespace NistP.Kernel
open Isa.Kernel
open Lean Meta Elab NistP.Edge

inductive Entry where
  | source (c : Name) (e : Expr) | func (f : String) (c : Name) | data (n : Nat) (c : Name)
  deriving Inhabited

structure Writings where
  sources : Std.HashMap Expr Name := {}
  funcs : Std.HashMap String (Array Name) := {}
  data : Std.HashMap Nat (Array Name) := {}
  deriving Inhabited

def Writings.add (s : Writings) : Entry → Writings
  | .source c e => { s with sources := s.sources.insert e c }
  | .func f c => { s with funcs := s.funcs.alter f fun l => some ((l.getD #[]).push c) }
  | .data n c => { s with data := s.data.alter n fun l => some ((l.getD #[]).push c) }

initialize writings : SimplePersistentEnvExtension Entry Writings ←
  registerSimplePersistentEnvExtension { addEntryFn := Writings.add, addImportedFn := fun a => a.foldl (fun s l => l.foldl Writings.add s) {} }

/-- The value by compiled code; written constants without code are built from their terms. -/
unsafe def running (ty e : Expr) : M Obj := do
  let env ← getEnv
  let cs := e.getUsedConstants.filter fun c => isNoncomputable env c && (env.find? c matches some (.defnInfo { hints := .abbrev, .. }))
  let vals ← cs.mapM constValue
  let obj := mkConst ``NonScalar
  let arr := mkApp (mkConst ``Array [0]) obj
  let f ← withLocalDeclD `a arr fun a => do
    let subs ← cs.mapIdxM fun i c => do
      let t := (← getConstInfo c).type
      return mkApp3 (mkConst ``unsafeCast [1, ← getLevel t]) obj t (mkApp2 (mkConst ``pick) a (mkRawNatLit i))
    mkLambdaFVars #[a] (mkApp3 (mkConst ``unsafeCast [← getLevel ty, 1]) ty obj (e.replace fun | .const c _ => (cs.idxOf? c).map (subs[·]!) | _ => none))
  return (← evalExpr (Array Obj → Obj) (← mkArrow arr obj) f (safety := .unsafe) (checkMeta := false)) vals

unsafe def plain (ty : Expr) (o : Obj) : M Expr := do
  let (v, holes) ← quoteValue ty o
  unless holes.isEmpty do throwError "the value contains proofs"
  return v

/-- A constant with this value: one of `known`, or a new one. -/
unsafe def partOf {α : Type} [BEq α] (ty : Expr) (x : α) (known : Array Name) (name : Name) (note : Name → Entry) : M Expr := do
  for c in known do
    if (unsafeCast (← constValue c) : α) == x then return mkConst c
  let c ← addValue name ty (← plain ty (unsafeCast x)) (unsafeCast x)
  modifyEnv (writings.addEntry · (note name))
  return c

unsafe def programTerm (name : Name) (P : Program) : M Expr := do
  let pair (a b x y : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
  let (str, fn, nat) := (mkConst ``String, mkConst ``Func, mkConst ``Nat)
  let inits := mkApp (mkConst ``List [0]) (mkConst ``Init)
  let mut fs := #[]
  for (f, F) in P.funcs do
    let n := name ++ Name.mkSimple (if (← getEnv).contains (name ++ Name.mkSimple f) then s!"{f} {fs.size}" else f)
    fs := fs.push (pair str fn (mkStrLit f) (← partOf fn F ((writings.getState (← getEnv)).funcs.getD f #[]) n (.func f)))
  let mut ds := #[]
  for (al, d) in P.data do
    ds := ds.push (pair nat inits (mkRawNatLit al)
      (← partOf inits d ((writings.getState (← getEnv)).data.getD d.length #[]) (name ++ Name.mkSimple s!"data {ds.size}") (.data d.length)))
  let prod (a b : Expr) := mkApp2 (mkConst ``Prod [0, 0]) a b
  let list (t : Expr) (n : Name) (l : Array Expr) : MetaM Expr := do addPlain n (mkApp (mkConst ``List [0]) t) (← mkListLit t l.toList)
  return mkApp2 (mkConst ``Program.mk) (← list (prod str fn) (name ++ `funcs) fs) (← list (prod nat inits) (name ++ `data) ds)

/-- Programs inside lists and pairs become constants of their own. -/
unsafe def term (name : Name) (ty : Expr) (o : Obj) : StateRefT Nat M Expr := do
  let ty ← whnfD ty
  unless (ty.find? (·.isConstOf ``Program)).isSome do return ← plain ty o
  match ty.getAppFnArgs with
  | (``Program, _) =>
    let k ← modifyGet fun k => (k, k + 1)
    let n := name ++ Name.mkSimple s!"program{k}"
    addPlain n ty (← programTerm n (unsafeCast o))
  | (``List, #[α]) => mkListLit α (← (unsafeCast o : List Obj).mapM (term name α))
  | (``Prod, #[α, β]) =>
    let (a, b) := (unsafeCast o : Obj × Obj)
    return mkApp4 (mkConst ``Prod.mk [0, 0]) α β (← term name α a) (← term name β b)
  | _ => throwError "a program inside {ty}"

/-- The parts of a term as definitions with code. -/
partial def withCode (old : Environment) (name : Name) (e : Expr) : StateRefT (NameMap Expr) CoreM Expr := do
  for c in e.getUsedConstants do
    if (`_kernel).isPrefixOf c && !(← get).contains c && !(← getEnv).contains c then
      let some (.defnInfo d) := old.find? c | throwError "{c}"
      let v ← withCode old name d.value
      let n := name ++ Name.mkSimple s!"part{(← get).size}"
      withOptions (·.setBool `compiler.extract_closed false) <| addAndCompile <|
        .defnDecl { name := n, levelParams := [], type := d.type, value := v, hints := .abbrev, safety := .safe }
      modify (·.insert c (mkConst n))
  let m ← get
  return e.replace fun | .const c _ => m.find? c | _ => none

unsafe def write (name : Name) (ty e : Expr) (code : Bool) : M Unit := do
  if e.hasMVar || e.hasFVar then throwError "the term is not closed{indentExpr e}"
  let o ← running ty e
  if code then
    let (env, st) := (← getEnv, ← (← read).get)
    let v ← plain ty o
    let old ← getEnv
    setEnv env; (← read).set st
    let v ← (withCode old name v).run' {}
    withOptions (·.setBool `compiler.extract_closed false) <| addAndCompile <|
      .defnDecl { name, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }
  else
    let v ← if (← whnfD ty).isConstOf ``Program then programTerm name (unsafeCast o) else (term name ty o).run' 0
    discard <| addPlain name ty v
  modifyEnv (writings.addEntry · (.source name e))
  addDecl <| .defnDecl { name := name ++ `source, levelParams := [], type := ty, value := e, hints := .opaque, safety := .safe }      -- for scripts/basis.py
  addDocStringCore name s!"The value of `{← ppExpr e}`."

unsafe def holds (d : Expr) : M Bool := do return unsafeCast (← running (mkConst ``Bool) d)

/-- The value of the constant is that of the term, field by field. -/
unsafe def again (c : Name) (e : Expr) : M Bool := do
  let ty := (← getConstInfo c).type
  let mut todo := #[(← whnfD ty, ← constValue c, ← running ty e)]
  let mut seen : Std.HashSet (USize × USize) := {}
  let mut fields : Std.HashMap (Expr × Nat) (Array Expr) := {}
  while !todo.isEmpty do
    let (t, a, b) := todo.back!
    todo := todo.pop
    if ptrAddrUnsafe a == ptrAddrUnsafe b || seen.contains (ptrAddrUnsafe a, ptrAddrUnsafe b) then continue
    if let some x ← builtin? t a then
      if some x == (← builtin? t b) then continue else return false
    let s ← shapeOf t
    let ((i, xs), (j, ys)) := (s.split a, s.split b)
    unless i == j do return false
    unless isBoxed a || isBoxed b do seen := seen.insert (ptrAddrUnsafe a, ptrAddrUnsafe b)
    unless fields.contains (t, i) do
      fields := fields.insert (t, i) <| ← forallTelescope s.ctors[i]!.2 fun vs _ => (vs.zip s.kept[i]!).filterMapM fun (v, k) => do
        unless k do return none
        let d ← whnfD (← inferType v)
        if d.hasFVar then throwError "cannot compare values of type {t}"
        return d
    (← read).modify fun st => { st with alive := st.alive ++ xs ++ ys }
    for (d, x, y) in fields[(t, i)]!.zip (xs.zip ys) do todo := todo.push (d, x, y)
  return true

def closed (e : Term) (ty : Option Expr) : TermElabM (Expr × Expr) := do
  let e ← instantiateMVars (← Term.elabTermEnsuringType e ty <* Term.synthesizeSyntheticMVarsNoPostponing)
  return (e, ← instantiateMVars (← inferType e))

def roomy (x : TermElabM α) : TermElabM α := withTheReader Core.Context ({ · with maxHeartbeats := 0, maxRecDepth := 1000000 }) x

syntax (name := written) "written% " term:max : term
@[term_elab written] def elabWritten : Term.TermElab := fun stx ty => roomy do
  let ty ← ty.mapM instantiateMVars
  let (e, ty) ← closed ⟨stx[1]⟩ (ty.filter (!·.hasMVar))
  if let some c := (writings.getState (← getEnv)).sources[e]? then return mkConst c
  let base := (← getMainModule) ++ `written
  let env ← getEnv
  let some name := (List.range 100000).findSome? fun k => let n := base ++ Name.mkSimple s!"value{k}"; if env.contains n then none else some n | unreachable!
  M.run (unsafe write name ty e false)
  return mkConst name

/-- `f x` for `x` in the list `l`, from a table that is written out. -/
macro "written_on% " l:term:max f:term:max x:term:max : term => `(((written% (List.map (fun y => (y, $f y)) $l)).lookup $x).getD ⟨[], []⟩)

syntax (docComment)? "written " (&"compiled ")? ident " : " term " := " term : command
elab_rules : command | `($[$doc]? written $[compiled%$code]? $x : $t := $e) => Command.liftTermElabM <| roomy do
  let ty ← instantiateMVars (← Term.elabType t)
  let (e, _) ← closed e ty
  let name := (← getCurrNamespace) ++ x.getId
  M.run (unsafe write name ty e code.isSome)
  if let some d := doc then addDocStringCore name ((← getDocStringText d) ++ s!"  The value of `{← ppExpr e}`.")

/-- `found x : T := e` defines x as the value of a search, written out. -/
elab "found " x:ident " : " t:term " := " e:term : command => Command.liftTermElabM <| roomy do
  let ty ← instantiateMVars (← Term.elabType t)
  let (e, _) ← closed e ty
  let name := (← getCurrNamespace) ++ x.getId
  M.run do let o ← unsafe running ty e; discard <| unsafe addValue name ty (← unsafe plain ty o) o

/-- A control: compiled code finds that the statement holds; nothing is added. -/
elab (docComment)? "#control " x:ident " : " p:term : command => Command.liftTermElabM <| roomy do
  let (p, _) ← closed p (some (mkSort 0))
  let d ← mkDecide p
  unless ← M.run (unsafe holds (match p.eq? with | some (.const ``Bool _, b, .const ``true _) => b | _ => d)) do throwError "control {x.getId} fails"

end NistP.Kernel
