import GyreHelped.Engine.Proof.Luck.Bound
import GyreHelped.Engine.Proof.Luck.EarlyHide
/-! # The bound on luck, with no premise

`LuckBound` holds: the shift that hides a coin before it opens (`Hide.coinHidden`) gives the bound on early calls, and the
potential gives the rest (`luckBound`). -/
namespace GyreHelped.Engine.Luck

/-- **The bound on luck** (`LuckBound`), with no premise. -/
theorem luckBound_holds : LuckBound := luckBound Hide.coinHidden
end GyreHelped.Engine.Luck
