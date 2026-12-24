import Common.Laws
import Rime.Proof.OpenForm.Spec
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n}
def run (E : State ℓ W → N ℓ W Bool) (A : Attacker ℓ W) : N ℓ W Bool :=
  Hop.play (pure ((), State.empty)) (answer none id) (fun _ s => E s) A
def Collides : Prop := ∀ (ℓ : Line) (W : World ℓ.n), ∃ clash : State ℓ W → N ℓ W Bool,
  (∀ τ s, fixed τ (clash s) = .pure (decide (Clash τ s))) ∧ ∀ (A : Attacker ℓ W) (v : Gains) (m : ℕ),
    v.Bounds Call.isOra A → Sends Call.isOra A m →
    (game none id clash).chance A ≤ v.collide 1 (work ℓ * (m + 1)) (1 / 2 ^ 512)
def Repeats : Prop := ∀ (ℓ : Line) (W : World ℓ.n) τ (A : Attacker ℓ W) (m : ℕ), Sends Call.isOra A m →
  fixed τ (run (fun s => pure (decide (Twice s))) A) true ≤ (m : ℝ≥0∞) ^ 2 / 2 ^ 385
def Twins : Prop := ∀ (ℓ : Line) (W : World ℓ.n) τ (s : State ℓ W), fixed τ (twin s) = .pure (decide (Twin τ s))
def Joins : Prop := Sure → Collides → Repeats → Twins → Bound ∧ Apart
end Rime.OpenForm.Blame
