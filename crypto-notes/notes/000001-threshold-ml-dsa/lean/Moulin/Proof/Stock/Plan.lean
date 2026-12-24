import Moulin.Proof.Circuit.Base1
open Common Common.Coin

noncomputable section
namespace Shared.Circuit.Stock
open Classical Finset
open scoped ENNReal

variable {α : Type}

/-- The distribution of the result when the hash is the function `H`. -/
def lawH (H : Bytes → Out) (p : Coin.P α) : PMF α := Coin.law p fun x => some (H x)

end Shared.Circuit.Stock
