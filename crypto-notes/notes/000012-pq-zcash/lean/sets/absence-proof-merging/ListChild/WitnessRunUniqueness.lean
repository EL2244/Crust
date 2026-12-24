import ServiceChild.UniqueRun
import ListChild.AnyRunChildExtractor
/-! The run on a witness's words is unique, so the decode is one per witness and replay finds it. -/
open Classical
namespace CompiledCircuits.HiddenChildVerifier
open TowerField TowerProofs
attribute [local irreducible] text IndexedVerifierText.go DecW
theorem run_one {pk σ tr tr' γ} {P : OP _ (Rows.In × TowerProofs.CellExtract.Cell) γ} {ω} (a : RunOn pk (TowerProofs.CellExtract.bun.ideal.log ω P ∅) σ tr) (b : RunOn pk (TowerProofs.CellExtract.bun.ideal.log ω P ∅) σ tr') : tr = tr' :=
  have g := TowerProofs.CellExtract.bun.ideal.log_gr ω P ∅ fun _ m => (Finset.notMem_empty _ m).elim
  have ⟨_, a, u⟩ := a; have ⟨_, b, v⟩ := b; IndexedVerifierText.go_one (fun _ _ _ m m' => (g _ m).symm.trans (g _ m')) a b u v
/-- one decode per witness, for every cipher -/
theorem got_one {pk σ f g γ} {P : OP _ (Rows.In × TowerProofs.CellExtract.Cell) γ} {ω} (a : Got pk (TowerProofs.CellExtract.bun.ideal.log ω P ∅) σ f) (b : Got pk (TowerProofs.CellExtract.bun.ideal.log ω P ∅) σ g) : f = g :=
  have ⟨_, x, a, u, d⟩ := a; have ⟨_, y, b, v, e⟩ := b; d.one (run_one ⟨y, b, v⟩ ⟨x, a, u⟩ ▸ e)
#print axioms run_one
#print axioms got_one
end CompiledCircuits.HiddenChildVerifier
