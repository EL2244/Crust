import LedgerRules.SpreadQuorumSeal
import LedgerRules.ChildExtractor
/-! The spread quorum with the child's extractor. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits TowerProofs TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
attribute [local irreducible] HiddenChild.text HiddenChild.checkAsk HiddenChild.Got checkCWide in
theorem imageX_know {τ ρ : Type} {c : Cfg} {d y f ct pin} {aL : ℕ → AdL τ ρ} (Ln) (o : c.imageX d y f ct aL pin = true) : EndsE τ ρ c y f ct pin Ln (EndX d (c.dcK d.μ)) := have k := (partX (Bool.and_eq_true_iff.1 o).1).1; have ⟨_, a, b, _⟩ := kidWide k
  endsX Ln o fun n => ⟨capC fun _ l => Ideal.rare _ (fun _ => mt (downKAll n k)) fun A e => (Ideal.PrC_empty ..).trans_le (HiddenChild.child_know a b l A e), fun T => (HiddenChild.know_q a b T).imp fun _ => mt (downKAll n k)⟩
#print axioms imageX_know
end CompiledCircuits.Cfg
