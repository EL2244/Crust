import Common.Laws
import Rime.Counted.Proof.Library.Field.Base
open Common
noncomputable section
namespace Rime.Counted.Library.Named
open Classical Finset

def le (n x : ℕ) : Bytes := (List.range n).map fun i => .ofNat 256 (x / 256 ^ i)
def integer (d : Bytes) : ℕ := d.foldr (fun b x => b.val + 256 * x) 0

end Rime.Counted.Library.Named
