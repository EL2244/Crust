import Ml87.Glaze.Common.Ladder.Proof.Convolve
-- A copy of `Common.Ladder.Proof.Each`, cut to what is used here, with no constant changed.
/-! # Independent draws -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q α β γ : Type} {R : Q → Type} {n : ℕ}

theorem each_succ' (p : Fin (n + 1) → PMF β) :
    each (n + 1) p = (p 0).bind fun a => (each n fun i => p i.succ).map (Fin.cons a) := rfl
end Common.Ladder
