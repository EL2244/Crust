import RecursiveNode.LogBridge
/-! The good event of the children's log, as the joined ends take it. -/
set_option autoImplicit false
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum
attribute [local irreducible] ServiceTables.text ServiceTables.checkAsk ServiceTables.okAll ServiceOmPolys.omOk ServicePolyTest.omOk HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk Rel.checkCL
theorem con_log {γ : Type} (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (ω) : Con (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) := fun z y y' ⟨c, a, b⟩ ⟨c', a', b'⟩ => by
  have g := TowerProofs.ChildLayoutSteps.bun.ideal.log_gr ω A ∅ fun _ m => (Finset.notMem_empty _ m).elim
  cases show c = c' from (g _ a).symm.trans (g _ a'); exact b.symm.trans b'
/-- Both children, one cipher, one adversary, all circuit files and dials of one chain id: the two bounds add, each at all Q calls. No premise but Q. -/
theorem both (pk : W4) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ Both pk (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140 + 1 / 2 ^ 160) + Q ^ 2 / 2 ^ 256) := by
  have z : ∀ {p : Prop} {E : _ → Prop} {e : ℝ}, 0 ≤ e → (p → TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ E ω) ≤ e) → TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ (p → E ω)) ≤ e := fun {p _ _} n f => by
    by_cases y : p
    · exact (Ideal.Pr_mono _ fun _ => mt fun a _ => a).trans (f y)
    · simpa [y, Ideal.Pr] using n
  have ρ : 0 ≤ BlakeCipher.ρ := by norm_num [BlakeCipher.ρ]
  refine (Ideal.Pr_mono _ fun ω n => not_and_or.1 fun d => n ⟨con_log A ω, ?_⟩).trans ((Ideal.Pr_or ..).trans ((add_le_add
    (z (p := ServiceTables.okAll (ServiceTables.chid pk) = true ∧ ServicePolyTest.omOk (ServiceTables.SP pk) = true) (by positivity) fun y => ServiceTables.child_all y.1 ((ServicePolyTest.omOk_eq _).symm.trans y.2) AgreeCount.mca_hcs q A hQ)
    (z (p := HiddenChild.okAll (HiddenChild.chid pk) = true ∧ CompiledPolyTest.omOk (HiddenChild.SP pk) = true) (by positivity) fun y => HiddenChild.child_all y.1 ((CompiledPolyTest.omOk_eq _).symm.trans y.2) HiddenFolds.mca_hcChild q A hQ)).trans (le_of_eq (by ring))))
  rintro c h rfl
  exact ⟨fun _ _ _ _ _ _ _ _ _ n k => have u := Bool.and_eq_true_iff.1 k; downQv h n k (d.2 ⟨(Bool.and_eq_true_iff.1 u.1).2, u.2⟩), fun _ _ _ _ _ _ _ _ _ n k => have u := Bool.and_eq_true_iff.1 k; downSv h n k (d.1 ⟨(Bool.and_eq_true_iff.1 u.1).2, u.2⟩)⟩
/-- the sum is below 1 at 0.9997 x 2^128 calls (127.9995 bits) and above 1 at 2^128 -/
theorem bits2 : BlakeCipher.ρ * ((9997 * 2 ^ 128 / 10000 : ℝ) * (1 / 2 ^ 140 + 1 / 2 ^ 160) + (9997 * 2 ^ 128 / 10000) ^ 2 / 2 ^ 256) < 1 ∧ 1 < BlakeCipher.ρ * ((2 ^ 128 : ℝ) * (1 / 2 ^ 140 + 1 / 2 ^ 160) + (2 ^ 128) ^ 2 / 2 ^ 256) := by norm_num [BlakeCipher.ρ]
end CompiledCircuits.Cfg
#print axioms CompiledCircuits.Cfg.both
#print axioms CompiledCircuits.Cfg.bits2
