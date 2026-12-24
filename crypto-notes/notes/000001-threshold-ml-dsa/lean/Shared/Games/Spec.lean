import Common.MLDSA
open Common
noncomputable section
namespace Shared.Games
open Classical Finset Function

/-- Each coefficient of w, scaled from mod q to b bits and rounded. -/
def enc' (b : ℕ) (w : Vec 6 Fq) : Pad b := fun i => ((2 ^ (b + 1) * (w i).val + q) / (2 * q) : ℕ)

end Shared.Games
