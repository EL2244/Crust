import Glaze.Game.Quantum.Statement.Joined
import Glaze.Game.Quantum.Proof.Sessions.Funds
/-! # The join with the engine: what the protocol after the engine pays for its own calls -/
noncomputable section
namespace Glaze.Game.Quantum.Joining
open Common hiding Vec
open Common.Threshold Classical OnEngine Sessions.Paid
open Sess (Costs Pays)
variable {Γ : Setting} {P : Above Γ}

/-- A call of an oracle weighs 1, and a step weighs `b`. -/
def moveCost (b : ℕ) : Move P.scheme → ℕ | .oracle _ => 1 | .step .. => b | _ => 0
/-- The protocol starts with the budget `a`, pays for each move from its weight and the budget, loses none when coins are stored, and verifies within it. -/
structure Thrifty (M : Model P.scheme) (C : Finset (Party Γ.ρ)) (R b a : ℕ) (J : Config P.scheme → ℕ → Prop) : Prop where
  first : Pays (fun _ => 1) (rest C R M).init a fun y => J y.2
  host : Solvent (fun _ => 1) (rest C R M).answer (moveCost b) J
  store : ∀ id (t : Moulin.Engine.Task (setup Γ C R)) u g m, J g m → J (store id t u g) m
  last : ∀ f g m, J g m → Costs (fun _ => 1) ((rest C R M).last f g) m
/-- Glaze with its dealer and any draws has such a budget. -/
def Frugal : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey k C R (n : Numbers) Qr, Γ.ρ ∈ rows → n.Qa ≤ 2 ^ 72 →
  ∃ J, Thrifty (All.model D oneKey k n Qr) C R (2 ^ 22) (k * 2 ^ (Γ.ρ.N + 2) + 2 ^ 22 + 2 ^ 17 * n.Qa) J
end Glaze.Game.Quantum.Joining
