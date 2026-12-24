import Refine.RimeOpen.Statement.World
import Refine.Rime.Witness.Stock
import Refine.Rime.Proof.Bodies
/-! # The premises on outside calls and on signatures hold together at KMACXOF256 and ML-DSA-87 -/
namespace Rime.Tie.OpenTie.Witness
/-- At each line and all streams, an instance with the translated bodies of F and ML-DSA-87 meets the laws, and each signature
that it returns verifies. -/
def Stocked : Prop := ∀ (φ : Fns) (ℓ : Line) (κ : Caps (rowOf ℓ).n) (O : Oracles φ.stock κ), (∃ X, Computes (X := keyed X) φ.stock O) ∧
  ∀ k c m r s, φ.stock.sign k c m r = some s → φ.stock.verify (φ.stock.pub k) c m s
theorem stocked : Stocked := fun φ _ κ O => ⟨@Rime.Tie.Witness.bodies_at { mode := .plain } bodies_meet φ _ κ O, Rime.Tie.Witness.stock_sound φ⟩
end Rime.Tie.OpenTie.Witness
