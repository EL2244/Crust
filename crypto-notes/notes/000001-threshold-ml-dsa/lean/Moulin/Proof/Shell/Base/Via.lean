import Common.Prog
noncomputable section
namespace Shared.Games.Shared
open Classical Finset Function Common
open scoped ENNReal
variable {Q Q' Z Z' σ τ α β γ : Type} {R : Q → Type} {R' : Q' → Type}

section Via
variable (ρ : (x : Q) → Prog Q' R' (R x))
@[simp] theorem via_pure' (a : α) : (pure a : Prog Q R α).via ρ = pure a := rfl
@[simp] theorem via_sample' (p : PMF α) : (sample p : Prog Q R α).via ρ = sample p := rfl
end Via

end Shared.Games.Shared
