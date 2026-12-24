import LedgerRules.PinnedChildStep
import LedgerRules.OmTestChainId
import TowerProofs.ChildMcaCertificate
/-- The step below the design from three tests alone: the MCA instances are proved (mca_hcChild) -/
theorem CompiledCircuits.HiddenChild.child_fin {pk} (o : OmPolyForm.omOk (pinned [0, 0, 0, 0]) = true) (k : okAll (chid pk) = true) {T cap find pv m p L} (h : checkAsk (SP pk) T cap find pv m p L = true)
    {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (P : TowerProofs.OP _ (TowerProofs.Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (P.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ DownC pk T cap m pv (TowerProofs.ChildLayoutSteps.bun.ideal.log ω P ∅)) ≤ TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  child_step k ((OmPolyForm.omOk_chainId ..).trans o) TowerProofs.HiddenFolds.mca_hcChild h q P hQ
#print axioms CompiledCircuits.HiddenChild.child_fin
