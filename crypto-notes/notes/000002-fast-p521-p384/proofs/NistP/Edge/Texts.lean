import Lean
import NistP.Edge.Core
import NistP.Edge.Switches
import Isa.Source
/-!
# Texts and programs as terms

`c_texts N "a.h" ..` defines `N`, the names and texts of files (paths relative to the source file).
`addProgram` defines a program as a term: `N`, `N.f` for each function `f`, `N.data`.  Long bodies are cut into parts.
-/
namespace NistP.Edge
open Lean Elab Command

deriving instance ToExpr for Ty
deriving instance ToExpr for Op
deriving instance ToExpr for Ptr
deriving instance ToExpr for Val
deriving instance ToExpr for Init

def addDef (name : Name) (type value : Expr) (compile := true) : CoreM Unit := do
  let d := Declaration.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  if compile then withOptions (·.setBool `compiler.extract_closed false) (addAndCompile d) else addDecl d

/-- The term and its number of nodes; a subterm of more than `most` nodes becomes a definition. -/
partial def codeExpr (base : Name) (most : Nat) (c : Code) : StateT Nat CoreM (Expr × Nat) := do
  let node (k : Name) (fixed : List Expr) (sub : List Code) (order : List Expr → List Expr → List Expr := (· ++ ·)) := do
    let s ← sub.mapM (codeExpr base most)
    pure (mkAppN (mkConst k) (order fixed (s.map (·.1))).toArray, (s.map (·.2)).sum + 1)
  let n := mkRawNatLit
  let (e, size) ← match c with
    | .unset => node ``Code.unset [] [] | .num x => node ``Code.num [n x] [] | .fn f => node ``Code.fn [toExpr f] []
    | .glob g => node ``Code.glob [n g] [] | .get x => node ``Code.get [n x] [] | .set x a => node ``Code.set [n x] [a]
    | .bin o t a b => node ``Code.bin [toExpr o, toExpr t] [a, b] | .cast s t a => node ``Code.cast [toExpr s, toExpr t] [a]
    | .step k t a b => node ``Code.step [toExpr k, toExpr t] [a, b] | .narrow a b => node ``Code.narrow [] [a, b]
    | .span a => node ``Code.span [] [a] | .toInt a => node ``Code.toInt [] [a] | .toPtr a => node ``Code.toPtr [] [a]
    | .load k a => node ``Code.load [n k] [a] | .store k a b => node ``Code.store [n k] [a, b] | .probe k a => node ``Code.probe [n k] [a]
    | .copy o a b d => node ``Code.copy [toExpr o] [a, b, d] | .fill a b d => node ``Code.fill [] [a, b, d]
    | .apart a b d e => node ``Code.apart [] [a, b, d, e] | .alloca a => node ``Code.alloca [] [a]
    | .scope x a al b => node ``Code.scope [n x, n al] [a, b] fun f s => [f[0]!, s[0]!, f[1]!, s[1]!]
    | .seq a b => node ``Code.seq [] [a, b] | .ite a b d => node ``Code.ite [] [a, b, d] | .loop a b => node ``Code.loop [] [a, b]
    | .brk => node ``Code.brk [] [] | .cont => node ``Code.cont [] [] | .ret a => node ``Code.ret [] [a]
    | .call a b => node ``Code.call [] [a, b] | .nil => node ``Code.nil [] [] | .arg a b => node ``Code.arg [] [a, b]
    | .stop => node ``Code.stop [] []
  if size ≤ most then return (e, size)
  let name := base ++ Name.mkSimple s!"part{← modifyGet fun k => (k, k + 1)}"
  addDef name (mkConst ``Code) e
  pure (mkConst name, 1)

def listExpr (ty : Expr) (l : List Expr) (tail := mkApp (mkConst ``List.nil [0]) ty) : Expr :=
  l.foldr (mkApp3 (mkConst ``List.cons [0]) ty) tail

unsafe def programOfImpl (n : Name) : CoreM Program := evalConstCheck Program ``Program n
/-- The value of a program that is defined already. -/
@[implemented_by programOfImpl] opaque programOf (n : Name) : CoreM Program

/-- Functions and data that are the same in one of the programs `likes` are taken from there. -/
def addProgram (name : Name) (P : Program) (likes : List Name := []) (most := 2000) : CoreM Unit :=
    withTheReader Core.Context ({ · with maxHeartbeats := 0, maxRecDepth := 100000 }) do
  let pair (a b x y : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
  let known ← likes.mapM fun m => do pure (m, ← programOf m)
  let first (n : Name) : CoreM Expr := do
    let v := (← getConstInfo n).value!
    pure (if v.isConst && !v.isConstOf ``List.nil then v else mkConst n)
  let fs ← P.funcs.mapM fun (f, F) => do
    let n := name ++ Name.mkSimple f
    let e ← match known.find? (·.2.funcs.lookup f == some F) with
      | some (m, _) => first (m ++ Name.mkSimple f)
      | none => do
        let ((body, _), _) ← (codeExpr n most F.body).run 0
        pure (mkApp3 (mkConst ``Func.mk) (mkRawNatLit F.params) (mkRawNatLit F.vars) body)
    addDef n (mkConst ``Func) e
    pure (pair (mkConst ``String) (mkConst ``Func) (toExpr f) (if e.isConst then e else mkConst n))
  let inits := toTypeExpr (List Init)
  let ds ← P.data.zipIdx.mapM fun ((al, d), g) => do
    let n := name ++ Name.mkSimple s!"data{g}"
    let mut e := listExpr (mkConst ``Init) []
    if let some (m, k) := known.findSome? fun (m, Q) => (Q.data.findIdx? (·.2 == d)).map (m, ·) then e ← first (m ++ Name.mkSimple s!"data{k}")
    else
      for k in (List.range ((d.length + 255) / 256)).reverse do
        e := listExpr (mkConst ``Init) (((d.drop (256 * k)).take 256).map toExpr) e
        if k > 0 then addDef (n ++ Name.mkSimple s!"part{k}") inits e; e := mkConst (n ++ Name.mkSimple s!"part{k}")
    addDef n inits e
    pure (pair (mkConst ``Nat) inits (mkRawNatLit al) (if e.isConst then e else mkConst n))
  let dty := toTypeExpr (Nat × List Init)
  addDef (name ++ `data) (mkApp (mkConst ``List [0]) dty) (listExpr dty ds)
  let fty := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``Func)
  addDef name (mkConst ``Program) (mkApp2 (mkConst ``Program.mk) (listExpr fty fs) (mkConst (name ++ `data)))

def readTexts (files : Array StrLit) : CommandElabM (List (String × String)) :=
  files.toList.mapM fun f => do pure (C.fileName f.getString, ← Isa.readSource f.getString)

elab "c_texts " n:ident files:str+ : command => do
  let t ← readTexts files
  liftCoreM (addDef ((← getCurrNamespace) ++ n.getId) (toTypeExpr (List (String × String))) (toExpr t))

end NistP.Edge
