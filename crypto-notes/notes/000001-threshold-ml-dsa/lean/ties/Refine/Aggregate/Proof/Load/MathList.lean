import Refine.Aggregate.Statement.Packed.Lists

namespace Refine.Aggregate.Packed

open Aggregate.Iop.Fidelity.Tie (Limbs)

def RList.dimOk (R : RList) (d : Nat × Nat × Nat) : Bool :=
  6 ≤ d.1 && d.1 ≤ R.mu && d.2.2 ≤ d.2.1 && d.2.1 ≤ R.m && (d.2.2 = 5 || d.2.2 = 6)

def tplOk (p : Nat × List REntry) : Bool :=
  (p.1 = 5 || p.1 = 6) && p.2.all fun e => e.sel < 4 && e.r < 2 ^ p.1 && e.c < 64

def termOk (d : Option (Nat × Nat × Nat)) (rb : Option Nat) (t : RTerm) : Bool :=
  match d, rb with
  | some d, some rb => rb = d.2.2 && 1 ≤ t.len && t.len ≤ 2 ^ 30 &&
      t.r0 + t.sr * (t.len - 1) < 2 ^ (d.2.1 - d.2.2) && t.c0 + t.sc * (t.len - 1) < 2 ^ (d.1 - 6)
  | _, _ => false

def RList.formed (R : RList) : Bool :=
  let dims := R.dims.toArray
  let rbs := (R.tpls.map Prod.fst).toArray
  R.lty ≤ 16 && R.mu ≤ 29 && 6 ≤ R.m && R.m ≤ 30 && R.dims.length = 2 ^ R.lty &&
    R.dims.all R.dimOk && R.tpls.all tplOk && R.terms.all fun t => termOk dims[t.ty]? rbs[t.tpl]? t

end Refine.Aggregate.Packed
