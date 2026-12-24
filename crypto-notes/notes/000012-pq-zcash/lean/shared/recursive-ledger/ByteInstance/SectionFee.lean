import ByteInstance.WireNet
import LedgerRules.RelayHost
/-! The fee of a section. -/
namespace WalletNet
open LedgerRules
def secFee (x : FixedLane.Sc) : Nat := x.vin - Lane.vO x.outs
end WalletNet
