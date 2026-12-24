import Glaze.Game.Quantum.At228.Statement.Whole
import MoulinUnaided.Statement.EngineDrawn
import Glaze.Game.Statement.Engine

/-! # Glaze as a protocol over ideal coins, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Statement/Engine`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here. -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Above Attacker Counted Fresh Sign forgery reduce setup total)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.OnEngine.Fresh
end Glaze.Game.At228.OnEngine.Fresh
namespace Glaze.Game.At228.OnEngine.Sign
end Glaze.Game.At228.OnEngine.Sign
noncomputable section
namespace Glaze.Game.At228.OnEngine
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Cell Results Layout Task Setup Account Secrets Crs prior honest)
open MoulinUnaided.Engine (Rest Consistent honestPart)

open Sign Fresh

/-! ## The joined game -/
variable (Γ : Setting) (C : Finset (Party Γ.ρ)) (R : ℕ)
variable {Γ C R}
/-- Glaze itself, whose scheme is `scheme₃`. -/
abbrev glaze (Γ : Setting) : Above Γ where
  ν | .inl _ => Common.unif Out | .inr (.inl (.inl z)) => z.law | .inr (.inl (.inr z)) => z.law | .inr (.inr z) => z.law
  S := scheme₃ Γ
  setup := (scheme₃ Γ).setup
  step := (scheme₃ Γ).step
variable {P : Above Γ} (M : Model P.scheme)
variable (C R)
variable {M C R}

variable (r : ℕ) (A : Attacker C R M)

/-! ## The claims -/
/-- The key-only forger and the bound of `Unforgeable`, for a forger `A` over ideal coins. -/
def solver {Γ : Setting} (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) (U : PieceSet Γ.ρ) (j) (A : Adversary (scheme₃ Γ) (Forgery (types Γ))) :=
  forger n.extracted.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))
def bound (n : Numbers) (Qr N : ℕ) (x : ℝ) : ℝ := let n' := n.extracted; let Q : ℝ := n'.realized.calls
  proofLoss n N + poolLoss n' Qr N + 7.2 * n.Qa / 2 ^ 165 + 2⁻¹ ^ 215 + 3 * Q ^ 2 / 2 ^ 513 + 29 * Q / 2 ^ 256 +
    2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + (Q + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- **Unforgeability on the engine**, with the bound of `Unforgeable` inside the engine's terms. -/
def Secure : Prop := ∀ (Γ : Setting) C R (n : Numbers) Qr r (U : PieceSet Γ.ρ) j (A : Attacker (P := glaze Γ) C R (model₃ Γ n.Qa n.Qs Qr)),
  Γ.Specified n → C ⊆ U.1 → Counted A n.q n.qM → let B := solver C n Qr U j (reduce r A)
  forgery r A ≤ total r A (bound n Qr Γ.ρ.N (hardness U B)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- The join, with the claim over ideal coins as a hypothesis. -/
def Joined : Prop := Unforgeable → Secure

end Glaze.Game.At228.OnEngine
