import LedgerRules.KernelRuns
import LedgerRules.GameWinReductions
import LedgerRules.WideSigner
/-! Instances at the standard dials: a mined spend on free terms that does what its display says, and a byte instance that fits the configuration. -/
namespace LedgerRules
open List
variable {W : Type} [DecidableEq W] {c : Core W}
instance (x : Exec c) (D : Display c.Note W) : Decidable (Agrees x D) :=
  decidable_of_iff ((D.txid = x.head.txid ∧ D.pub = x.head.pub ∧ D.memo = x.head.memo ∧ D.ext = x.head.ext) ∧ (∀ e ∈ D.last, x.epoch ≤ e) ∧
    total D.ins = total D.outs + total D.chg.toList + D.net ∧
    (∀ k ∈ D.chg, x.head.fee ≤ D.cap ∧ c.owner (c.atFee k x.head.fee) = c.owner k ∧
      c.value (c.atFee k x.head.fee) + x.head.fee = c.value k ∧ pos x.mv.chg = pos [sv (c.atFee k x.head.fee)]) ∧
    (D.chg = Option.none → 0 < D.rest) ∧ D.ins <+~ x.mv.ins ∧ (D.outs ++ D.conds).map sv <+~ x.mv.outs ∧
    (x.mv.ins.length + x.mv.outs.length ≤ D.rest + D.ins.length + D.outs.length + D.conds.length ∨
      x.mv.ins.length + (pos x.mv.outs).length ≤ D.rest + D.ins.length + (pos ((D.outs ++ D.conds).map sv)).length))
    ⟨fun ⟨⟨a, b, d, e⟩, f, g, h, i, j, k, l⟩ => ⟨a, b, d, e, f, g, h, i, j, k, l⟩,
     fun ⟨a, b, d, e, f, g, h, i, j, k, l⟩ => ⟨⟨a, b, d, e⟩, f, g, h, i, j, k, l⟩⟩
namespace ChainCircuits.KernelRuns
set_option maxRecDepth 100000 in
/-- The spend of pay is mined at fee 1, and it agrees with the display that was pressed: one input, four outputs and the change, nothing unshown. -/
theorem spend_agrees : ∃ w, run env (World.start D) (pay ++ [.prove 2 0 1 1 0 [], .mine 1 [2]]) = some w ∧ ∃ n ∈ w.nodes, ∃ x ∈ n.exec, ∃ y ∈ w.presses,
    Agrees x y.2 ∧ x.head.fee = 1 ∧ y.2.ins.length = 1 ∧ y.2.outs.length = 4 ∧ y.2.chg.isSome = true ∧ y.2.rest = 0 :=
  ((Option.any_eq_true ..).1 (by decide +kernel : (run env (World.start D) (pay ++ [.prove 2 0 1 1 0 [], .mine 1 [2]])).any (fun w => decide (∃ n ∈ w.nodes, ∃ x ∈ n.exec, ∃ y ∈ w.presses,
    Agrees x y.2 ∧ x.head.fee = 1 ∧ y.2.ins.length = 1 ∧ y.2.outs.length = 4 ∧ y.2.chg.isSome = true ∧ y.2.rest = 0)) = true)).imp fun _ h => ⟨h.1, of_decide_eq_true h.2⟩
end ChainCircuits.KernelRuns
end LedgerRules
namespace CompiledCircuits.Cfg
/-- BLAKE3 for the ledger's tags and TurboSHAKE128 for the history files fit the standard dials, with either signer -/
theorem stdFour_fit : stdFour.ok = true ∧ stdFour.Fit (stdFour.instQ rfl stdFour.chid LedgerRules.ChainCircuits.QuadByteHash.p12) ∧
    stdFourW.ok = true ∧ stdFourW.Fit (stdFourW.instQ rfl stdFourW.chid LedgerRules.ChainCircuits.QuadByteHash.p12) :=
  ⟨stdFour_P.2.2.2.2, fitInst rfl stdFour_P.2.2.2.2 _ _, stdFourW_P.2.2.2.2.2, fitInst rfl stdFourW_P.2.2.2.2.2 _ _⟩
end CompiledCircuits.Cfg
#print axioms LedgerRules.ChainCircuits.KernelRuns.spend_agrees
#print axioms CompiledCircuits.Cfg.stdFour_fit
