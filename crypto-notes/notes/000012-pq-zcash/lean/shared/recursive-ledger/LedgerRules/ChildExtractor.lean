import LedgerRules.PlainLedgerEnd
import LedgerRules.GradedChildExtractor
/-! With the child's extractor, for one child shape only: each V assignment gets the erasure decode of its own run. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
def dcK (c : Cfg) (μ : HiddenVerifierText.Map) : Dcd := fun D w => c.DecK D (w ∘ μ.c)
variable {c : Cfg}
attribute [local irreducible] HiddenChild.text HiddenChild.checkAsk HiddenChild.Got checkCWide
/-- AllK is one event for all circuits of one chain id -/
theorem downKAll {c0 ex p L gh x m g D} (n : c.ts = 1) (k : c.checkCWide c0 ex p L gh x m g = true) (d : AllK c.chid D) : DownCChild ex L gh n (c.dcK m) D := fun w z =>
  have ⟨_, _, _, _, _, u⟩ := kidWide k; have ⟨_, ab, f, ca, H⟩ := (d u).2 w z; ⟨_, ⟨f, ca, rfl⟩, (unit_q n k (d u).1 z ab H).2⟩
theorem endK_iff {d : AdC} {n : c.ts = 1} {h D ch W} : EndQ d.L d.L' d.g d.gs n h (c.dcK d.μ) D ch W ↔ EndK ⟨d.p, d.p', d.L, d.L', d.g, d.gs, d.a, d.a'⟩ d.μ n h D ch W := Iff.rfl
theorem imageQ_know {τ ρ : Type} {d y f ct pin} {aL : ℕ → AdL τ ρ} (Ln) (o : c.imageQ d y f ct aL pin = true) : EndsQ τ ρ c d y f ct pin Ln (c.dcK d.μ) := have k := laneV o; have ⟨_, a, b, _⟩ := kidWide k
  endsQ Ln o fun n => ⟨capC fun _ l => Ideal.rare _ (fun _ => mt (downKAll n k)) fun A e => (Ideal.PrC_empty ..).trans_le (HiddenChild.child_know a b l A e), fun T => (HiddenChild.know_q a b T).imp fun _ => mt (downKAll n k)⟩
#print axioms downKAll
#print axioms endK_iff
#print axioms imageQ_know
end CompiledCircuits.Cfg
