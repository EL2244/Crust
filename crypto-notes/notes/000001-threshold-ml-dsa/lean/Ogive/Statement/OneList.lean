import Ogive.Statement.Three.Game
import Ogive.Statement.Pairs.Game
/-! # Approvals on one list -/
noncomputable section
namespace Ogive
open Classical Finset Common
variable {f : Form} {Γ : Setting}

/-- No one list on the message, with T approvers, was answered by all its honest approvers. -/
def Scattered : Goal f Γ := fun log msg =>
  ¬ ∃ d₁, ∃ r : Ask f Γ, r.msg = msg ∧ #r.approvers = Γ.T ∧ ∀ i ∈ r.approvers, i ≠ Γ.u → (⟨i, d₁, r⟩ : Entry f Γ) ∈ log
/-- **A signature needs T - 1 honest approvals on one list, or T if u is no approver.** A forgery without them is a win. -/
def OneList : Prop := ∀ Γ : Setting, (∀ 𝒜 : Three.Adversary Γ, (Three.game Scattered).chance 𝒜 ≤ (Three.game Unopened).chance 𝒜) ∧
  ∀ slots (𝒜 : Pairs.Adversary slots Γ), (Pairs.game Scattered).chance 𝒜 ≤ (Pairs.game Unopened).chance 𝒜
end Ogive
