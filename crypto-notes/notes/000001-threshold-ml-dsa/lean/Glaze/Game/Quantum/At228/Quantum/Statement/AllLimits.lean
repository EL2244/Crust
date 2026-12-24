import Glaze.Game.Quantum.At228.Quantum.Statement.AllOracles
import Glaze.Game.Quantum.Statement.AllLimits

/-! # `G` in superposition: where the bound is void, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Quantum/Statement/AllLimits`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here. Calls of `G` count in `q` and `h`, so they enter the terms of the argument, which never reads `G`. -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Above setup)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.Quantum.Tossing
export Glaze.Game.Quantum.Tossing (allTotal)
end Glaze.Game.At228.Quantum.Tossing
noncomputable section
namespace Glaze.Game.At228.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Classical OnEngine
open MoulinUnaided.EngineWire (Suite wire)

/-- **Where the bound is void**: from `d q = 2²²⁵` on, and from `2¹⁶⁸` calls of either kind on, also calls of `G` alone. There the bounds of `AllSecure` hold for each program. -/
def AllVoid : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) r (A : OnWire.Attacker M Φ) (n : Numbers) Qr k e q d h l m (x : ℝ),
  Γ.Fits n → 0 ≤ x → 2 ^ 225 ≤ d * q ∨ 2 ^ 168 ≤ q + (h + 520 * l) →
  OnWire.forgery r A ≤ allTotal r A (.quantum q d h) m (joinedBound Γ C n Qr k e q d (h + 520 * l) l x)

end Glaze.Game.At228.Quantum.Tossing
