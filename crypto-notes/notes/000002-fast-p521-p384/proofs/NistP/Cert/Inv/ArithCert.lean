import Lean
import NistP.Arith.CertElab
/-!
# Certificates read from files and checked by the kernel

`arith_cert name : spec on f` proves `name : check spec [] f cert final = true` for the certificate in the file
`certs/<namespace>.<name>.json` beside the source.  With the environment variable `ARITH_CERT_DIR` set (and the
search imported) it finds the certificate and writes that file instead; see Small/A64/certs.sh.
-/
namespace NistP.Arith
open Lean Elab Command Term Meta Isa


unsafe def evalCertImpl (e : Lean.Expr) : TermElabM (List Cmd × Final) := do
  evalExpr (List Cmd × Final) (← inferType e) e
@[implemented_by evalCertImpl] opaque evalCert (e : Lean.Expr) : TermElabM (List Cmd × Final)

def addData (name : Name) (val : Lean.Expr) : TermElabM Unit := do
  addDecl <| .defnDecl { name, levelParams := [], type := ← inferType val, value := val, hints := .abbrev, safety := .safe }

elab "arith_cert " n:ident " : " spec:term " on " f:term : command => do
  let base := (← getCurrNamespace) ++ n.getId
  let file := s!"{(← getCurrNamespace).getString!}.{n.getId}.json"
  if let some dir ← IO.getEnv "ARITH_CERT_DIR" then
    liftTermElabM do
      let e ← elabTermAndSynthesize (← `($(mkIdent `NistP.Arith.Hint.searchAndCheck) $spec [] (fun _ _ => []) $f)) none
      let c ← elabTermAndSynthesize (← `(let r := $(← exprToSyntax e); if check $spec [] $f r.1 r.2 then r else ([], r.2))) none
      let r ← evalCert (← instantiateMVars c)
      if r.1.isEmpty then throwError "no certificate found for {file}"
      IO.FS.writeFile (System.FilePath.mk dir / file) (toJson r).compress
    return
  let text ← IO.FS.readFile ((System.FilePath.mk (← getFileName)).parent.getD "." / "certs" / file)
  let (cmds, fin) : List Cmd × Final ← ofExcept (Json.parse text >>= fromJson?)
  liftTermElabM do
    let a := cmds.toArray
    let k := (a.size + 99) / 100
    let mut tail := toExpr ([] : List Cmd)
    for j in [0:k] do
      let i := k - 1 - j
      let nm := base ++ Name.mkSimple s!"part{i}"
      addData nm ((a.extract (100 * i) (100 * (i + 1))).foldr (fun c r => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Cmd) (toExpr c) r) tail)
      tail := mkConst nm
    addData (base ++ `cmds) tail
    addData (base ++ `final) (toExpr fin)
  elabCommand (← `(theorem $n : check $spec [] $f $(mkIdent (base ++ `cmds)) $(mkIdent (base ++ `final)) = true := by
    decide +kernel))

end NistP.Arith
