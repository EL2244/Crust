import Proof.Keccak.ShareSound
import Proof.Keccak.Cert
/-! keccak_share N R h proves N.holds : ∀ {F} x, h.Holds x (R.fn.eval F x), for a routine or segment R whose Keccak part has no calls. -/
namespace PQ.Keccak
open Isa Isa.Core Isa.X86 Isa.Sym Lean Elab Command Meta

elab "keccak_share " N:ident R:ident h:term:max : command => do
  let N := (← getCurrNamespace) ++ N.getId
  let R := (← liftTermElabM (realizeGlobalConstNoOverload (mkIdentFrom R (R.getId ++ `fn)))).getPrefix
  liftTermElabM do
    let he ← instantiateMVars (← Term.elabTermEnsuringType h (mkConst ``Share))
    let hv ← unsafe evalExpr Share (mkConst ``Share) he
    let fn ← evalC Fn ``Fn (R ++ `fn)
    let ((x, _), s) := Search.term ({}, {}) hv.term
    let r := x.walk (tables ()) [] fn (hv.ins fn.nIn)
    unless check [] ⟨r.x.prog, hv.ins fn.nIn, hv.outs s⟩ fn r.hints do
      let bad := ((hv.outs s).zip r.outs).zipIdx.filter fun ((u, v), _) => !agrees r.x.P u v
      throwError "refused: {bad.length} results differ, first (wanted, found, number) {short (bad.take 3)}"
    let prog ← addChained (N ++ `prog) (mkConst ``Desc) (r.x.prog.map descE)
    addDef (N ++ `last) natT (natE s)
    discard <| addChecked N (listE (prodT natT (mkConst ``Summary)) []) (mkApp3 (mkConst ``Summary.mk) prog
      (mkApp2 (mkConst ``Share.ins) he (natE fn.nIn)) (mkApp2 (mkConst ``Share.outs) he (mkConst (N ++ `last)))) (mkConst (R ++ `fn)) r.hints
  let id (M x : Lean.Name) := mkIdent (`_root_ ++ M ++ x)
  elabCommand (← `(theorem $(id N `holds) {F : Calls} (x : List W) : Share.Holds $h x (Fn.eval F $(id R `fn) x) :=
    share_sound $(id R `ok) $(id N `checked) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) x))

end PQ.Keccak
