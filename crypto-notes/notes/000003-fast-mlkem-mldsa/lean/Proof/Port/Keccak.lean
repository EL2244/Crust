import Proof.Port.Run.Permute
import Proof.Port.FlatSound
import Proof.Keccak.Cert
import Proof.Lanes.Command
import Proof.Top.Backs
import Proof.Kem.Join
/-! # The portable Keccak routines: `keccak_flat N r count` proves `N.steady` -/
namespace PQ.Port
open Isa Isa.Core Isa.X86 Isa.Sym Lean Elab Command Meta PQ.Keccak PQ.Top

def alignedSig (r count : Nat) : Sig := { a64 := true, params := [.both 200, .input (8 * r * count), .const count] }

def Absorbing (name : String) (r count : Nat) : Prop :=
  ∀ X Λ, Steady (wrapped keccakText) X Λ name { Common.meaning 0 (.one true r count) with sig := alignedSig r count }

theorem absorbing {name r count fs F f prog outs hs}
    (found : fs.map (fun e : String × NistP.Edge.Func => List.lookup e.1 (wrapped keccakText).funcs) = fs.map (fun e => some e.2))
    (own : List.lookup name (wrapped keccakText).funcs = some F)
    (flat : runTight (some "fastpq_keccak_one_portable") keccakText.globs (alignedSig r count) fs F = some (f.body, f.outs))
    (side : sized (alignedSig r count) f.nIn = true) (wf : wfBody f.nIn f.body = true)
    (h : check.k perm.table ⟨prog, Keccak.inputs [] f.nIn, outs⟩ f hs = true) (ho : ordered prog 0 = true)
    (he : outs.map (outOf (terms prog 0 .nil)) = (oneWant true r count).map some) (hl : f.outs.length = (oneWant true r count).length)
    (hn : f.nIn = (alignedSig r count).size) : Absorbing name r count := fun _ _ =>
  (Steady.untight · rfl rfl) <| steady_calling (C := perm.calls) keccakText.globs_eq found own (fun _ e => by cases e; exact perm.steady) flat side wf fun x _ => by
    have w : Worded (alignedSig r count) := worded (by simp [alignedSig, Param.both, Param.input, Nat.mul_assoc])
    have e : cut (alignedSig r count).inSizes ((alignedSig r count).words x) = cut (alignedSig r count).inSizes x :=
      Kem.cut_words _ (by simp [Lanes.start, alignedSig, Sig.inSizes, Sig.size, Sig.ins, Param.both, Param.input, Span.cells, List.zipIdx]) x
    refine ⟨_, ?_, rfl⟩
    show _ = oneResult true r count (toWords (cut (alignedSig r count).inSizes x).flatten)
    rw [← e, w.words, ← one_eval]
    exact top_sound (check_sound wf perm.holds (check.k_eq ▸ h)) ho he x _
      (fun i hi => by simp [Sig.words, List.getD_eq_getElem?_getD, ← hn, hi]) (fun _ h => absurd h List.not_mem_nil) (by simp [Fn.eval, hl])

elab "keccak_flat " N:ident r:num count:num : command => do
  let name := Syntax.mkStrLit s!"fastpq_keccak_one{8 * r.getNat}_portable"
  elabCommand (← `(c_function $N keccakText $name (alignedSig $r $count) "fastpq_keccak_one_portable"))
  let R := (← getCurrNamespace) ++ N.getId
  liftTermElabM <| deep do
    let fn ← evalC Fn ``Fn (R ++ `fn)
    let want := oneWant true r.getNat count.getNat
    let (x, ids) := start want []
    let T := [(0, ← evalC Summary ``Summary ``perm.summary)]
    let w := { x with summaries := T }.walk (tables ()) [(0, ← evalC Fn ``Fn ``perm.fn)] fn (Keccak.inputs [] fn.nIn)
    let outs := want.map (named ids)
    unless check T ⟨w.x.prog, Keccak.inputs [] fn.nIn, outs⟩ fn w.hints do throwError "refused: {report w.lost}"
    let prog ← addChained (R ++ `prog) (mkConst ``Desc) (w.x.prog.map descE)
    let os ← addChained (R ++ `outs) (mkConst ``Keccak.V) (outs.map vE)
    let fe := mkConst (R ++ `fn)
    let S := mkApp3 (mkConst ``Summary.mk) prog (mkApp2 (mkConst ``Keccak.inputs) (listE (prodT natT (mkConst ``W)) []) (mkApp (mkConst ``Fn.nIn) fe)) os
    discard <| addChecked R (mkConst ``perm.table) S fe w.hints
  let id (x : Lean.Name) := mkIdent (`_root_ ++ R ++ x)
  elabCommand (← `(theorem $(id `steady) : Absorbing $name $r $count :=
    absorbing $(id `found) $(id `own) $(id `flat) (by kernel_rfl) $(id `wf) $(id `checked) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)))

end PQ.Port
