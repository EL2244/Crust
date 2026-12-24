import Proof.Stack.Contract
import Proof.Routine.Extract
/-!
# Running the check in the kernel

After `ready p`, `stack_check N p a64 fixed wanted` proves `N : ∀ f, wanted f = true → ∀ entry, p.labels.lookup f = some entry → Accepted p a64 fixed entry`.
-/
namespace PQ.Stack
open Isa Isa.Core Isa.X86 Isa.Sym Lean Elab Command Meta

theorem accepted {p : Program} {a64 fixed} {wanted : String → Bool} {code sems K cuts n} (h1 : code = Trie.ofList p.code) (h2 : sems = code.meanings)
    (h3 : kinds (arch a64 fixed) sems = K) (h4 : closed (arch a64 fixed) K cuts n = true)
    (h5 : p.labels.all (fun e => known cuts e.2 (start a64) || !wanted e.1) = true) :
    ∀ f, wanted f = true → ∀ entry, p.labels.lookup f = some entry → Accepted p a64 fixed entry := fun f w entry l k => by
  subst h1 h2 h3
  obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 l
  have := List.all_eq_true.1 h5 (f, entry) (by simp [e])
  exact known_ok (closed_ok h4 k) (by simpa [w] using this)

elab "stack_check " N:ident p:ident a:term:max fx:term:max w:term:max : command => do
  let n := (← getCurrNamespace) ++ N.getId
  let pn ← liftTermElabM (realizeGlobalConstNoOverload p)
  liftTermElabM <| withTheReader Core.Context ({ · with maxHeartbeats := 0, maxRecDepth := 1000000 }) <| withOptions (Elab.async.set · false) do
    let v ← unsafe evalExpr Program (mkConst ``Program) (mkConst pn)
    let G ← instantiateMVars (← Term.elabTermAndSynthesize (← `(arch $a $fx)) none)
    let g ← unsafe evalExpr Arch (mkConst ``Arch) G
    let first ← unsafe Term.evalTerm Stack.St (mkConst ``Stack.St) (← `(start $a))
    let wanted ← unsafe Term.evalTerm (String → Bool) (← mkArrow (mkConst ``String) (mkConst ``Bool)) w
    let K := kinds g (Trie.ofList v.code).meanings
    let (cuts, bad) := search g K ((v.labels.filter (wanted ·.1)).map (·.2, first)) []
    unless bad.isEmpty do throwError "refused: {bad.map (where_ v)}"
    let define (x : Name) (ty : Expr) (o : NonScalar) := unsafe do Isa.Kernel.addValue (n ++ x) ty (← Isa.Kernel.quoteValue ty o).1 o
    let (k, _) ← Isa.Kernel.M.run do
      pure (← define `kinds (mkApp (mkConst ``Trie) (mkConst ``Kind)) (unsafe unsafeCast K), ← define `cuts (mkConst ``Cuts) (unsafe unsafeCast cuts))
    addDeep <| .thmDecl { name := n ++ `kinds_eq, levelParams := [], type := ← mkEq (mkApp2 (mkConst ``kinds) G (mkConst (pn ++ `sems))) k, value := ← mkEqRefl k }
  let id (x : Name) := mkIdent (`_root_ ++ x)
  elabCommand (← `(theorem $N : ∀ f, $w f = true → ∀ entry, List.lookup f (Program.labels $p) = some entry → Accepted $p $a $fx entry :=
    accepted (cuts := $(id (n ++ `cuts))) (n := 10000) $(id (pn ++ `trie_eq)) $(id (pn ++ `sems_eq)) $(id (n ++ `kinds_eq)) (by decide +kernel) (by decide +kernel)))

end PQ.Stack
