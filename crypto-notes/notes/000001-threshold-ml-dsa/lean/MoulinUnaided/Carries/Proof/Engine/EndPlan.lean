import Moulin.Proof.Engine.EndPlan
import MoulinUnaided.Carries.Proof.Model.Network
open Common Common.Coin
noncomputable section
namespace Moulin.Engine.End
open Classical Finset
open Moulin.Sampler (w weights)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β σ Q' : Type} {R : Q' → Type}

def CountsC : Prop := ∀ κ (G : Setup) (D : Scene G) j,
  cost κ (drawn j) + ⨆ x, cost κ (D.partyC j x).run ≤ total κ

def ThroughC : Prop := ∀ κ m (G : Setup) (F : Face G) (α : Type) (ρ : Rules G) s (μ : Mode F) (exact : ℕ → Bool)
  (paid : Finset ℕ) (B : ℝ≥0∞) (𝒜 : Adv F α) i,
  (∀ c < ρ.nb, if c ∈ paid then μ.exact c = m ∧ exact c else exact c = μ.exact c ∧ ¬ (m ∧ μ.exact c)) →
  (∀ u c a v, c < ρ.nb → Quiet κ m (μ.pass u c a v)) →
  (∀ c t j, cost κ (drawn j) + ⨆ x, cost κ (μ.code c (scene ρ s t) j x).run ≤ B) →
  Rel κ m (fun _ _ => True) (#paid * B) (runsC ρ s μ 𝒜 i) (runsC ρ s { μ with exact := exact } 𝒜 i)
end Moulin.Engine.End
