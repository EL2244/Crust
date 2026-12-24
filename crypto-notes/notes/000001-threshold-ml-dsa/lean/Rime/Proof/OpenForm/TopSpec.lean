import Quantum.Statement.Model
import Rime.Proof.OpenForm.Spec
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Shared.Games Common
def Host : Prop := ∀ (ℓ : Line) (W : World ℓ.n) z (s : State ℓ W), answer none id (.ora z) s = (·, s) <$> call z
def Counted : Prop := ∀ (ℓ : Line) (W : World ℓ.n), Correct W.identity → ∀ (A : Attacker ℓ W) (q m : ℕ),
  Law.Calls Call.isOra (A ()) q → Sends Call.isOra A m → let c : ℝ := q + work ℓ * (m + 1)
  (game none id guilty).chance A ≤ c * (c - 1) / 2 ^ 513 + m ^ 2 / 2 ^ 385 + (game none id twin).chance A
def Quantum : Prop := ∀ (ℓ : Line) (W : World ℓ.n), Correct W.identity →
  ∀ (A : _root_.Quantum.Attacker Unit (Call ℓ W) Call.Reply Unit) (q d h m : ℕ), A.Caps Call.isOra 1 q d h →
  Sends Call.isOra A.shadow m → let n : ℝ := work ℓ * (m + 1)
  (game none id guilty).chance A.shadow ≤ (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) / 2 ^ 512
    + m ^ 2 / 2 ^ 385 + (game none id twin).chance A.shadow
def Claims : Prop := Sure ∧ Bound ∧ Apart ∧ Packs ∧ Host ∧ Counted ∧ Quantum
end Rime.OpenForm.Blame
