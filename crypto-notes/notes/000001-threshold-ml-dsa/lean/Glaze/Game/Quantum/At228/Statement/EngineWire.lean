import Glaze.Game.Quantum.At228.Statement.Engine
import MoulinUnaided.Statement.EngineCompiled
import Glaze.Game.Statement.EngineWire

/-! # Glaze with its coins from the lattice engine on real messages, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Statement/EngineWire`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here. -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Above Attacker Counted forgery reduce setup total)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.OnWire
export Glaze.Game.OnWire (Attacker Counted forgery reduce total)
end Glaze.Game.At228.OnWire
noncomputable section
namespace Glaze.Game.At228.OnWire
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Function Classical JointTest OnEngine
open Finset hiding image
open Moulin.Engine (Setup Face After Crs nth)
open MoulinUnaided (EngineWire.Desk EngineWire.Code EngineWire.toPrf EngineWire.below EngineWire.Attacker EngineWire.Move)
open MoulinUnaided.EngineWire (Suite Limits Open Net wire constants toHash guesses naming compiling Bounded)

variable {Γ : Setting} {P : Above Γ} (M : Model P.scheme) {C : Finset (Party Γ.ρ)} {R : ℕ} (Φ : Suite (setup Γ C R))
variable {M Φ} (r : ℕ) (A : Attacker M Φ)

/-! ## The claims -/
/-- **Unforgeability on real messages**, with the bound of `Unforgeable` inside these terms. -/
def Secure : Prop := ∀ (Γ : Setting) C R (n : Numbers) Qr (Φ : Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j
  (A : Attacker (P := glaze Γ) (model₃ Γ n.Qa n.Qs Qr) Φ) m q, Γ.Specified n → C ⊆ U.1 → Bounded A m q → Counted A n.q n.qM → let B := solver C n Qr U j (reduce r A)
  forgery r A ≤ total r A m q (bound n Qr Γ.ρ.N (hardness U B)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- The join, with the claim over ideal coins as a hypothesis. -/
def Joined : Prop := Unforgeable → Secure

end Glaze.Game.At228.OnWire
