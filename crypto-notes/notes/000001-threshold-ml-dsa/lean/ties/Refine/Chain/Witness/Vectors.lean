import Refine.Chain.Witness.Vectors.Walk
import Refine.Chain.Witness.Vectors.Made
/-! # The translated client on the test vectors: top theorems -/
namespace Refine.Chain.Witness.Vectors

theorem walk : Walk := let ⟨a, b, c, h, _⟩ := walked; ⟨a, b, c, h⟩
theorem refused : Refused := let ⟨a, b, c, h, r, _⟩ := walked; ⟨a, b, c, h, r⟩
theorem further : Further := let ⟨a, b, c, h, _, r⟩ := walked; ⟨a, b, c, h, r⟩
theorem pinned : Pinned := pinned_holds
theorem made : Made := made_holds

end Refine.Chain.Witness.Vectors
