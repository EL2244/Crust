-- Counterpart under static corruption: `MoulinMajority.Proof.PostPlan`.
import Moulin.Proof.Majority.Post.Core
import MoulinMajority.Adaptive.Static.Proof.PostPut
import MoulinMajority.Adaptive.Static.Proof.PostSpec
open MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

def World.PassedAt (w : World G) (k : ℕ) : Prop := ∃ I ∈ w.committed.map (·.1), (w.tables.reverse.map (·.1)).idxOf? I = some k
def Splitting : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (U : Above G) (k : ℕ) (f₁ f₂ : First U), G.Ok → Fitting ρ →
  f₁.Local k → f₂.Local k → (∀ w a κ, w.index a.transcript ≠ some k → f₁ w a κ = f₂ w a κ) →
  ∀ (x : Move G) (z : World G × U.σ), ¬ AtPass k x z.1 → ¬ (z.1.Dead k ∨ z.1.PassedAt k) →
    Post.Splits (fun ω : Draw G => step ρ ((withFirst ρ f₁).given k ω))
      (fun ω => step ρ ((withFirst ρ f₂).given k ω)) (fun ω z => (z.1.put k ω, z.2)) (fun z ω => z.1.Explains ρ k ω)
      (fun z => z.1.Dead k ∨ z.1.PassedAt k) x z
def Agreeing : Prop := ∀ (G : Setup) (α : Type) (ρ : Task G → Plan) (U : Above G) (pay : Pay U α) (k : ℕ) (f₁ f₂ : First U),
  G.Ok → Fitting ρ → (∀ w a κ, w.index a.transcript ≠ some k → f₁ w a κ = f₂ w a κ) →
  ∀ ω (w : World G) s A, w.Explains ρ k ω → w.PassedAt k → valOn ρ k pay f₁ ω A (w.put k ω, s) = valOn ρ k pay f₂ ω A (w.put k ω, s)
@[simp] theorem put_empty (k : ℕ) (ω : Draw G) : (World.empty : World G).put k ω = .empty := rfl
theorem posterior_of (hK : Keeps) (hS : Splitting) (hA : Agreeing) : Posterior := by
  intro G α ρ U pay k f₁ f₂ hG hρ hU l₁ l₂ agree dead stop A s
  have e (ω : Draw G) : (World.empty : World G).Explains ρ k ω := by
    rw [World.Explains, put_empty]; exact (hK G ρ hG hρ).1
  have := Post.posterior_core (drawLaw (G := G)) (fin := fun a (z : World G × U.σ) => pay a z.2)
    (Dead := fun z => z.1.Dead k ∨ z.1.PassedAt k)
    (Stop := fun x z => AtPass k x z.1) (fun ω ω' z => congrArg (·, z.2) (put_put z.1 k ω ω'))
    (fun x z hs hd => hS G ρ U k f₁ f₂ hG hρ l₁ l₂ agree x z hs hd)
    (fun ω z A ex hd => hd.elim (dead ω z.1 z.2 A ex) fun hp => (hA G α ρ U pay k f₁ f₂ hG hρ agree ω z.1 z.2 A ex hp).le)
    (fun x g z hx hd => stop x g z.1 z.2 hx fun t => hd (.inl t)) A (.empty, s)
  simp only [Post.among, e, if_true, put_empty] at this
  exact this
end MoulinMajority.Adaptive
