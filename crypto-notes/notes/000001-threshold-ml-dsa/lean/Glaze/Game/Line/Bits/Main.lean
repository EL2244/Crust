import Glaze.Game.Proof.Line.BitsTop
import Glaze.Game.Proof.Line.BitsThird
/-! # Glaze: the heavy draws as programs on fair bits -/
namespace Glaze.Game.Line.Bits

theorem onBits : OnBits := onFairBits
theorem noThird : NoThird := Line.noThird
theorem failsOnBits : FailsOnBits := Line.failsOnBits

end Glaze.Game.Line.Bits
