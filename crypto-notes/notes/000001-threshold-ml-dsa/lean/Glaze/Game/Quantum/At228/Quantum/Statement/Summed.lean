import Glaze.Game.Quantum.At228.Quantum.Statement.OnNetwork
import Glaze.Game.Quantum.Statement.Summed

/-! # One sum with the heavy draws inside, at 228 bits

Each claim is the one of the same name in `Glaze/Game/Quantum/Statement/Summed`, at the parameters for 228 bits and up to `2¹²⁸` queries in `2⁶⁴` layers. The limits and costs of
`Quantum/Statement/Joined` in this folder hold here. The claims fold the third bound of `InFigures`, whose cross term is larger than that of the fourth.
They are for classical calls of `G` and for the engine's own network, and `Quantum/Statement/ShortCounts` has the sum for its calls in superposition. -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Summed advantageRoot)
end Glaze.Game.At228.Quantum
noncomputable section
namespace Glaze.Game.At228.Quantum
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest _root_.Quantum OnEngine

/-- **On real messages**, with classical calls of `G`. -/
def SecureSummed : Prop := OnAll fun Γ P _ k C _ n Qr Φ r U j _ _ ν 𝒜 q d h l m g => k = 256 → P.Meets (2⁻¹ ^ 44) →
  Sized Γ n (Fintype.card Φ.Tag) Qr r d h l m g → n.spill ≤ 2⁻¹ ^ 272 → q ≤ 2 ^ 128 → let A := 𝒜.plays ν
  Summed (OnWire.forgery r A) (engineAdvantages r A m g)
    (advantageRoot n (hardness U (wholeForger n Qr C U j (baredLaw (Φ := Φ) r ν) (Networked.bared r 𝒜 ν) (2 * l)))) (3.25 / 2 ^ 18) (2 ^ (-32.6 : ℝ))
/-- **On the engine's own network**, at the same counts. -/
def NetSummed : Prop := OnNetAll fun Γ P _ k C _ n Qr r U j _ _ ν 𝒜 q d h l => k = 256 → P.Meets (2⁻¹ ^ 44) → NetSized Γ n Qr r d h l →
  n.spill ≤ 2⁻¹ ^ 272 → q ≤ 2 ^ 128 → let A := 𝒜.plays ν
  Summed (OnEngine.forgery r A) (netAdvantages r A)
    (advantageRoot n (hardness U (wholeForger n Qr C U j (Netted.baredLaw r ν 𝒜) (Netted.bared r ν 𝒜) (2 * l)))) (3.25 / 2 ^ 18) (2 ^ (-32.6 : ℝ))

end Glaze.Game.At228.Quantum
