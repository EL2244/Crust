import Aggregate.Circuit.Statement.Fidelity.Lists

/-! # A list of terms in the form that the code holds -/

namespace Refine.Aggregate.Packed
open Aggregate.Iop.Fidelity.Tie (Limbs)
/-- An entry of a template. -/
structure REntry where
  (sel r c : Nat)
  e : Limbs
deriving DecidableEq
/-- A term with its run. -/
structure RTerm where
  (ty tpl r0 sr c0 sc len : Nat)
  coef : Limbs
deriving DecidableEq
/-- A list. A type has (mu, m, rb), and a template has rb and its entries. -/
structure RList where
  (mu m lty : Nat)
  dims : List (Nat × Nat × Nat)
  tpls : List (Nat × List REntry)
  terms : List RTerm
deriving DecidableEq
/-- The plain list with each index replaced by its value. -/
def ofPlain (L : Aggregate.Iop.Fidelity.Tie.Terms) : RList :=
  let v (i : Nat) : Limbs := L.vals.getD i (0, 0, 0, 0)
  { mu := L.stack.1, m := L.stack.2.1, lty := L.stack.2.2, dims := L.dims.toList
    tpls := L.tpls.toList.map fun p => (p.1, p.2.map fun x => ⟨x.1 / 4096, x.1 / 64 % 64, x.1 % 64, v x.2⟩)
    terms := L.terms.map fun t => ⟨t.ty, t.tpl, t.r0, t.sr, t.c0, t.sc, t.len, v t.coef⟩ }
end Refine.Aggregate.Packed
