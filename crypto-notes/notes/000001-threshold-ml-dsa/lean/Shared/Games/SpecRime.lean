import Common.MLDSA
open Common
noncomputable section
namespace Shared.GamesRime
open Classical Finset Function
variable {n m : ℕ}

def enc (b : ℕ) (w : Vec 6 Fq) : Pad b := fun i => ((2 ^ (b + 1) * (w i).val + q) / (2 * q) : ℕ)
def dec (x : Pad m) : Vec 6 Fq := fun i => ((2 * q * (x i).val + 2 ^ m) / 2 ^ (m + 1) : ℕ)

end Shared.GamesRime
