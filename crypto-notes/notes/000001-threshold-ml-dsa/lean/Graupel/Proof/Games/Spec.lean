import Common.MLDSA
open Common
noncomputable section
namespace Graupel.Proof.Games
open Classical Finset Function
variable {n m : ℕ}

def dec (x : Pad m) : Vec 6 Fq := fun i => ((2 * q * (x i).val + 2 ^ m) / 2 ^ (m + 1) : ℕ)

end Graupel.Proof.Games
