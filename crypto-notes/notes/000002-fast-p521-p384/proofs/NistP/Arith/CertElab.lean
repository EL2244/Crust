import Lean
import NistP.Arith.CertData
import Isa.Word.Text
/-!
# Certificates as terms

`cert_literal name "file"` defines `name : Cert` as a literal term, for evaluation by the kernel.
-/
namespace NistP.Arith
open Lean Elab Command

local instance (priority := high) rawNat : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩
local instance (priority := high) rawInt : ToExpr Int :=
  ⟨fun | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
       | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n), mkConst ``Int⟩

local instance : ToExpr Isa.Atom := ⟨Isa.Word.atomExpr, mkConst ``Isa.Atom⟩

deriving instance ToExpr for Poly
deriving instance ToExpr for Piece
deriving instance ToExpr for Cmd
deriving instance ToExpr for Final
deriving instance ToExpr for EquivHint
deriving instance ToExpr for EquivHints
deriving instance ToExpr for NistP.Expr
deriving instance ToExpr for Slp

def addPlain (name : Name) (type value : Lean.Expr) (compile := false) : CoreM Unit := do
  let d := Declaration.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  addDecl d
  if compile then compileDecl d else modifyEnv (addNoncomputable · name)

/-- A list in pieces, each of which continues with the next. -/
def addPieces {α : Type} [ToExpr α] (name : Name) (l : Array α) (compile := false) : CoreM Lean.Expr := do
  let ty := toTypeExpr α
  let n := (l.size + 63) / 64
  let mut tail := mkApp (mkConst ``List.nil [0]) ty
  for j in [0:n] do
    let i := n - 1 - j
    let e := (l.extract (64 * i) (64 * i + 64)).foldr (fun x r => mkApp3 (mkConst ``List.cons [0]) ty (toExpr x) r) tail
    let nm := name ++ Name.mkSimple s!"part{i}"
    addPlain nm (mkApp (mkConst ``List [0]) ty) e compile
    tail := mkConst nm
  pure tail

elab "cert_literal " name:ident file:str : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let c := Cert.ofText (← IO.FS.readFile (dir / file.getString))
  let base := (← getCurrNamespace) ++ name.getId
  liftCoreM do
    let ls ← addPieces (base ++ `lines) c.prog.lines.toArray true
    addPlain (base ++ `prog) (mkConst ``Slp) (mkApp3 (mkConst ``Slp.mk) (toExpr c.prog.nIn) ls (toExpr c.prog.outs)) true
    let cs ← addPieces (base ++ `cmds) c.cmds.toArray
    let hs ← addPieces (base ++ `hints) c.equiv.lines.toArray
    addPlain base (mkConst ``Cert) (mkApp4 (mkConst ``Cert.mk) (mkConst (base ++ `prog)) cs (toExpr c.final)
      (mkApp3 (mkConst ``EquivHints.mk) (toExpr c.equiv.keep) hs (toExpr c.equiv.outs)))

end NistP.Arith
