import Refine.RimeOpen.Statement.Game
import Rime.OpenForm.Statement.Numbers
/-! # The bound with numbers in the open form, for the code

The right sides are those of Rime/OpenForm/Statement/Numbers.lean, for the adversary behind the front and twice its messages. The limits
of that file and of Statement/Bound hold here too. -/
noncomputable section
namespace Rime.Tie.OpenTie.Code
open Common Rime.Bound Rime.Keygen
def Numbers : Prop := ∀ (φ : Fns), ∀ ℓ ∈ lines, ∀ (κ : Caps (rowOf ℓ).n) (code : Tables φ κ → rime.Ext),
  (∀ g, Computes (X := code g) φ g.oracles) → ∀ U i k, Outer.Premises (W := φ.world κ) U i (wire φ κ) k → Outer.Capped (φ.world κ) →
  ∀ win (A : Player φ κ (Forgery (G φ κ))) qH N, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A N →
    chance code k True win A ≤ Outer.fewestTerms (w := wire φ κ) win U i (toModel A) (Outer.unit ℓ qH (2 * N)) ∧
    chance code k False win A ≤ Outer.partyTerms win U i (Outer.direct (w := wire φ κ) (toModel A)) (Outer.unit ℓ qH (2 * N))
end Rime.Tie.OpenTie.Code
