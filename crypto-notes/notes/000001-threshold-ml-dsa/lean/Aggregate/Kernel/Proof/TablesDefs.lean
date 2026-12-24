import Aggregate.Circuit.Statement.Fidelity.Stack
import Aggregate.Kernel.Proof.RowsDefs
/-! # Tables 8 to 13 of the stack (section 6 of specs/aggregate-proof-system.md) as packed data, and their agreement with a list -/

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fidelity.Stack

def codeDat (tpls rows vals : NT) (terms : TT) : Dat :=
  let p : Plc := ⟨0, 0, .s 0 1 0 0 0, .l 0⟩
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 10, terms, tpls, rows, vals, p, p, p, p, p, p, 0, 0⟩

def halves (L : Terms) (t : Term) : List Full :=
  let m := 2 ^ ((L.template t).1 - 5)
  (List.range m).map fun h => ⟨m * t.r0 + h, m * t.sr, t.c0, t.sc, t.len, 1, 5,
    ((L.block valQ t).filter fun e => e.row / 32 = h).map fun e =>
      (4096 * e.sel + 64 * (e.row % 32) + e.col, pack e.e)⟩

def single (e : Entry Q) : Full :=
  ⟨e.row / 32, 0, e.col / 64, 0, 1, 1, 5, [(4096 * e.sel + 64 * (e.row % 32) + e.col % 64, pack e.e)]⟩

def fitsIn (L : Terms) (t : Term) : Bool :=
  let rb := (L.template t).1
  5 ≤ rb && 2 ^ rb * (t.r0 + t.sr * (t.len - 1) + 1) ≤ 2 ^ 18 &&
    (L.block valQ t).all fun e => e.sel < 4 && e.row < 2 ^ rb

def codeAgrees (D : Dat) (L : Terms) (ty : Nat) : Bool :=
  if ty = 10 then
    let es := (L.entries valQ ty).map turn
    es.all (fun e => e.row < 2 ^ 18) && sorted (es.map single) = sorted D.full
  else
    let ts := L.terms.filter fun t => t.ty = ty
    ts.all (fitsIn L) && sorted (ts.flatMap (halves L)) = sorted D.full

def stackAgrees (ds : List Dat) (ly : Lay) (ln : Nat) (L : Terms) : Bool :=
  L.stack = (ly.MU, ly.M, 4) && ds.length = 6 &&
    (ds.zipIdx.all fun d => codeAgrees d.1 L (8 + d.2)) && unusedOk L ly ln

end Aggregate.Iop.Fidelity.Kernel
