import Rime.Proof.Shake.Relabel
import Rime.Proof.Shake.StockSpec
namespace Rime.Shake.Stock
theorem shows_pad : Shows B.bytes pad := fun _ => funext fun i => (seedOf_bytes _ i (by omega)).trans (dif_pos i.2)
end Rime.Shake.Stock
