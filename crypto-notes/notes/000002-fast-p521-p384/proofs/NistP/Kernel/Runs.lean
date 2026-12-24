import NistP.Kernel.RecordSafe
import Isa.Sym.Rel
import NistP.Word.Rows
/-! # Further runs whose states hold a proof, as loops; the table of a program's instructions -/
namespace NistP.Kernel
open Isa.Kernel
open Lean Meta Isa Isa.Sym NistP.Word Isa.Word

def relStep (g : Cfg) (uses : Trie (List Use)) (rel : List Nat) (x : St × Guard) : Option (St × Guard) := stepRG g uses rel x.1 x.2

theorem iter_rel {g uses rel} : ∀ n x, iter (relStep g uses rel) n x = runRG g uses rel n x.1 x.2
  | 0, _ => rfl
  | n + 1, x => by
    simp only [iter, runRG, relStep]
    cases stepRG g uses rel x.1 x.2 with
    | none => rfl
    | some y => exact iter_rel n y

@[kernel_rule] theorem runRG_rule {g uses rel n S G r} (h : iter (relStep g uses rel) n (S, G) = r) :
    runRG g uses rel n S G = r := h ▸ (iter_rel n (S, G)).symm

def orderStep (T : Trie Stmt) : List Nat × SEnv × Bld → Option (List Nat × SEnv × Bld)
  | ([], _) => none
  | (j :: r, e, b) =>
    match T.get j with
    | some s => let t := symStmt false keepCall s j e b; some (r, t.1, t.2)
    | none => some (r, e, b)

theorem iter_order {T} : ∀ {l e b s}, iter (orderStep T) l.length (l, e, b) = some s → Rows.symOrder T l e b = s.2
  | [], _, _, _, h => by cases h; rfl
  | j :: r, e, b, s, h => by
    simp only [List.length_cons, iter, orderStep, Rows.symOrder] at h ⊢
    cases c : T.get j <;> rw [c] at h <;> exact iter_order h

@[kernel_rule] theorem symOrder_rule {T l e b s r} (h : iter (orderStep T) l.length (l, e, b) = some s) (k : s.2 = r) :
    Rows.symOrder T l e b = r := k ▸ iter_order h

kernelize relStep
kernelize orderStep

/-- `Trie.ofList p.code` is the table `p.trie`, where that exists. -/
def trieHandler : Handler := fun _ g e => do
  let #[_, code] := e.getAppArgs | return false
  let p ← match code with
    | .proj _ 0 p => pure p
    | .app (.const ``Isa.Core.Program.code _) p => pure p
    | _ => return false
  let some pn := p.constName? | return false
  unless (← getEnv).contains (pn ++ `trie_eq) do return false
  let some (_, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  unless v.isMVar do return false
  v.mvarId!.assign (mkConst (pn ++ `trie))
  g.assign (← mkEqSymm (mkConst (pn ++ `trie_eq)))
  return true

initialize handlers.modify (·.insert ``Trie.ofList trieHandler)

end NistP.Kernel
