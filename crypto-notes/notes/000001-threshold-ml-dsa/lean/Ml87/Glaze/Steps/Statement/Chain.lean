import Common.Oracle
import Ml87.Common.Dist
import Glaze.Statement.Forced
import Glaze.Statement.Attempt
-- A copy of `Glaze.Statement.Chain`, cut to what is used here, with no constant changed.
/-! # Glaze: the price of one release

Of the chain of games in the source, this copy keeps the one definition that the bound reads (`Numbers.price` in `Game/Statement`). It holds no claim.
The figures of the bound at this set are read off by `Reading` in `Game/Statement/Figures`. -/
noncomputable section
namespace Glaze

/-- `Λ_r / Q_s = 0.51 α' ε² + 3 h 2⁻⁷⁷`, the price of one release in nats (the theorem of proofs/glaze.md). It is a bound for a Rényi order `2 ≤ α' ≤ 2²⁸`, a ripple
`ε ≤ 2^-40.5` of the comb and `h ≤ 128` honest signers. The second term pays for the cut of each latent at `2⁻⁷⁸` on both sides, in dimension 257 at both
parameter sets. At the order 5,975 with nine honest signers, `2⁶⁴` releases cost 0.0265 nat. -/
def releasePrice (α ε : ℝ) (h : ℕ) : ℝ := 0.51 * α * ε ^ 2 + 3 * h * (2 : ℝ)⁻¹ ^ 77

end Glaze
