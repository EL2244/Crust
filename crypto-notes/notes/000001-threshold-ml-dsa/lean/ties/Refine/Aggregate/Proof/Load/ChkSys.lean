import Refine.Aggregate.Proof.Abs
import Refine.Aggregate.Proof.Load.MathLst
import Refine.Aggregate.Proof.Std
import Refine.Aggregate.Proof.Table.MathPoints
import Refine.Aggregate.Statement.Systems
open aggregate_verify.table

namespace Refine.Aggregate.Load.Chk

open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.KeyLists Aggregate.Iop.Fidelity.Tie Refine.Aggregate.Packed aggregate_verify

def limbsOf (z : Array U64 4#usize) : Limbs := (z.val[0]!.val, z.val[1]!.val, z.val[2]!.val, z.val[3]!.val)

def printed (t : terms.Terms 4#usize) : RList where
  mu := t.mu_max.val
  m := t.m_max.val
  lty := t.lty.val
  dims := t.types.val.map fun d => (d.mu.val, d.m.val, d.rb.val)
  tpls := t.templates.val.map fun p =>
    (p.rb.val, p.entries.val.map fun x => ⟨x.1.val, x.2.1.val, x.2.2.1.val, limbsOf x.2.2.2⟩)
  terms := t.terms.val.map fun x => ⟨x.ty.val, x.tpl.val, x.run.r0.val, x.run.sr.val, x.run.c0.val,
    x.run.sc.val, x.run.len.val, limbsOf x.coef⟩

theorem toLst_printed (t : terms.Terms 4#usize) : toLst (printed t) = absTerms t := by
  simp only [toLst, printed, absTerms, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp, toTpl, List.map_map]
  rfl

end Refine.Aggregate.Load.Chk
