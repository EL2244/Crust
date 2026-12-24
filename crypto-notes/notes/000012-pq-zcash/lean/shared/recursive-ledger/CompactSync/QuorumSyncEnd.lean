import CompactSync.GradedSyncEnd
import LedgerRules.ReleaseEnd
/-! The end with spread quorums for the node that syncs from bounded proofs. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe List TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.MaskedVerifierText
variable {σ τ ρ : Type} {c : Cfg} {m : ByteArray} {d : AdTop} {μ : HiddenVerifierText.Map} {g : Prog × Lay} {a : ListProofImage.Ad σ} {f : ℕ → AdF} {aL : ℕ → AdL τ ρ} {row : ℕ → ℕ} {pin : TowerProofs.Rows.D}
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj okBase TowerProofs.ByteImages.FTwoLanes.Cel StepGa ChainAN DownI tagLift cids setB tie margins gapped check checkP checkC checkS sec StepT LastT Four QGB in
/-- the top's step for the syncing node at the same closed numbers -/
theorem relSpread_syncA (Ln : Lane W4) (o : c.relSpread m d μ g a f aL row pin = true) : ∃ (n : c.ts = 1) (h : c.ok = true), let I := c.instQ n c.chid QuadByteHash.p12
    TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧ c.Four I Ln i (LastT m d μ Ln n h) (StepT m d μ Ln n h) ∧
      (∀ Q : ℕ, TowerProofs.GSeal.ideal.Rare (¬ StepGa I c.P c.Hs Ln i ·) ∅ Q (cG 4 Q)) ∧ (∀ T, QGB T (¬ StepGa I c.P c.Hs Ln i ·) (1 / 2 ^ 132)) ∧ ChainAN I c.P c.Hs Ln i (LastT m d μ Ln n h) := by
  obtain ⟨n, h, u, i, rfl, s⟩ := relSpread_end Ln o
  obtain ⟨x, o⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨w, o⟩ := Bool.and_eq_true_iff.1 o
  have v := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).2).1
  have k := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 v).1).1
  have t : (c.instQ n c.chid QuadByteHash.p12).cv DomainTagNumber.it ≠ Leaf.Z ∧ (opn i.1).h = pq ((c.instQ n c.chid QuadByteHash.p12).cv DomainTagNumber.it) := (fitInst n h c.chid QuadByteHash.p12).cv ▸ tagS k
  have y := FinMargins i (Bool.and_eq_true_iff.1 w).1 (Bool.and_eq_true_iff.1 x).1
  exact ⟨n, h, u, i, rfl, s, fun Q => (y.1 Q).1.imp fun _ => mt (stepGa1 t.1 t.2), fun T => (y.2 T).1.imp fun _ => mt (stepGa1 t.1 t.2), chainAN⟩
#print axioms relSpread_syncA
end CompiledCircuits.Cfg
