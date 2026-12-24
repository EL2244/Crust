import Refine.Aggregate.Proof.Table.ModMathAcc
import Refine.Aggregate.Proof.Table.Stmt
open Aggregate.Iop.Compile Aggregate.Iop.KeyLists Aggregate.Iop.Mod.Scheme

namespace Refine.Aggregate.Table.Mod
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop aggregate_verify Refine.Aggregate.Table
open Aggregate.Iop.Mod.Compiled (own pinOf)

theorem expand_at_acc (b : Cls) (hb : table.lookup b.val ≠ none)
    (st : layout.Stack) (cols : Usize) (carried : Slice U64) (free : ℕ → Word)
    (h1 : st.mu_max.val = (pinOf own b).MU) (h2 : st.m_max.val = (pinOf own b).M)
    (h3 : st.lty.val = (pinOf own b).lty) (hc : cols.val = Mod.Scheme.cz b)
    (hl : 4 * (cols.val + 24) ≤ carried.val.length)
    (hf : ∀ i < 4 * (cols.val + 24), free i = Aggregate.Reader.pt (wds carried.val) i) :
    table.accumulator.expand_at st cols carried ⦃ r => wds r.val = Mod.Scheme.accWords b free ⦄ := by
  obtain ⟨c1, c2, c3, -⟩ := class_fits b hb
  have hs : SmallStack st := by
    have := pin_small b
    unfold SmallStack; omega
  refine spec_mono (expand_at_spec st cols carried hs) fun r hr => ?_
  rw [hr, h1, h2, h3, c3, hc]
  rw [hc] at hl hf
  exact expandList_eq b c1 c2 (by simpa using hl) hf

theorem statement_pins {Nw : ℕ} (F : Mod.Scheme.Fixed Nw) (b : Cls) (com : CompileOuter.Words Nw)
    (x : Names) (free : ℕ → Word) (level : U64) (key root msg acc payload : Slice U64)
    (hv : level.val = 65535) (hk : wds key.val = List.ofFn (F.key b))
    (hr : wds root.val = (List.range 7).map fun i => com.at (1 + i))
    (hm : wds msg.val = saltOf com) (ha : wds acc.val = Mod.Scheme.accWords b free)
    (hp : wds payload.val = Mod.Scheme.payload F b com x) :
    statement.build.statement 4#usize level key root msg acc payload ⦃ r =>
      wds r.val = Mod.Scheme.statement F com b x free ⦄ := by
  have l1 := congrArg List.length hk
  have l2 := congrArg List.length hr
  have l3 := congrArg List.length hm
  have l4 := congrArg List.length ha
  have l5 := congrArg List.length hp
  have := pin_small b
  have := payload_small F b com x
  simp only [wds_length, List.length_ofFn, List.length_map, List.length_range, List.length_append, saltOf,
    List.length_cons, List.length_nil, accWords_length, Mod.Scheme.nv] at l1 l2 l3 l4 l5
  refine spec_mono (statement_spec level key root msg acc payload (by omega)) fun r h => ?_
  rw [h, hk, hr, hm, ha, hp, show wd level = 65535 from Fin.ext hv, statementList_eq]

end Refine.Aggregate.Table.Mod
