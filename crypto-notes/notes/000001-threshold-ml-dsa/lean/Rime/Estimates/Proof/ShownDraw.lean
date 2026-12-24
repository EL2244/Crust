import Rime.Estimates.Proof.ShownDrawRoute
noncomputable section
namespace Rime.Estimates.Shown
namespace Late
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}

section
variable (g : (z : Ora ρ W ⊕ Dig) → Both ρ W z)
def cell (gid : Dig) : Draw ρ := g (.inr (g (.inl (.inl gid))))
end

end Late
end Rime.Estimates.Shown
