import Refine.Aggregate.Proof.Load.Accumulator
import Refine.Aggregate.Proof.Load.Form
open Aggregate.Iop.Fields aggregate_verify.table
namespace Refine.Aggregate.Load
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify Aggregate.Iop Aggregate.Iop.CompileOuter

theorem side_by_side_ok (S : Sys K E2 E4) (t : terms.Terms 4#usize) (h : Good t)
    (hU : t.mu_max.val = S.MU) (hM : t.m_max.val = S.M) (hl : t.lty.val = S.lty) (hv : ∀ P, value t P = S.tab P) :
    own.Own.side_by_side t ⦃ r => ∀ o, r = .Ok o → OwnOk S o ⦄ :=
  Lanes.side_by_side_spec Form.formSpec S t h hU hM hl hv

theorem accumulator_at_ok (S : Sys K E2 E4) (t : terms.Terms 4#usize) (st : layout.Stack) (cols : Usize)
    (h : Good t) (hU : t.mu_max.val = S.MU) (hM : t.m_max.val = S.M) (hl : t.lty.val = S.lty)
    (hv : ∀ P, value t P = S.tab P) (hs : StackOk S st) (h6 : 6 ≤ cols.val) :
    accumulator.Accumulator.«at» t st cols ⦃ r => ∀ a, r = .Ok a → AccumulatorOk S cols.val a ⦄ :=
  Lanes.at_spec Form.formSpec S t st cols h hU hM hl hv hs h6

end Refine.Aggregate.Load
