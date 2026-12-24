import Common.Oracle
import Shared.Shell.Line.SpecMoulin
noncomputable section
namespace Shared.Games.Shared
open Classical Finset Function Common
open scoped ENNReal
variable {Q Q' Z Z' σ τ α β γ : Type} {V : Z → Type}

section Fixed
variable (g : (z : Z) → V z)
@[simp] theorem fx_pure' (a : α) : fixed g (pure a : Prog Z V α) = PMF.pure a := rfl
@[simp] theorem fx_ret' (a : α) : fixed g (.ret a : Prog Z V α) = PMF.pure a := rfl
@[simp] theorem fx_call' (z : Z) : fixed g (call z) = PMF.pure (g z) := rfl
@[simp] theorem fx_draw' (p : PMF β) (k : β → Prog Z V α) :
    fixed g (.draw p k) = p.bind fun b => fixed g (k b) := rfl
@[simp] theorem fx_ask' (z : Z) (k : V z → Prog Z V α) : fixed g (.ask z k) = fixed g (k (g z)) := rfl
end Fixed

end Shared.Games.Shared
