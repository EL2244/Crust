import LedgerRules.SpreadQuorumEnd
import LedgerRules.ReleaseForm
/-! The release end. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.MaskedVerifierText
variable {σ τ ρ : Type} {c : Cfg} {m : ByteArray} {d : AdTop} {μ : HiddenVerifierText.Map} {g : Prog × Lay} {a : ListProofImage.Ad σ} {f : ℕ → AdF} {aL : ℕ → AdL τ ρ} {row : ℕ → ℕ} {pin : TowerProofs.Rows.D} (Ln : Lane W4)
attribute [local irreducible] margins gapped imageSpread Four Downs StepsX okGraded LastT StepT in
/-- the release end -/
theorem relSpread_end (o : c.relSpread m d μ g a f aL row pin = true) : ∃ (n : c.ts = 1) (h : c.ok = true), TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧
    c.Four (c.instQ n c.chid QuadByteHash.p12) Ln i (LastT m d μ Ln n h) (StepT m d μ Ln n h) :=
  have ⟨s, o⟩ := Bool.and_eq_true_iff.1 o; have ⟨n, h, ⟨p, i, e, _⟩, _⟩ := imageSpread_end Ln o; ⟨n, h, p.1, i, e, (imageSpread_down Ln o n h i e).four (e ▸ s)⟩
#print axioms relSpread_end
end CompiledCircuits.Cfg
