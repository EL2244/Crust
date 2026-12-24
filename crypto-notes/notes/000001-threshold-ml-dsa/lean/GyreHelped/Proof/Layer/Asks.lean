import GyreHelped.Proof.Layer.Starts
import GyreHelped.Proof.Online.Closed
import GyreHelped.Proof.Asks
/-! # The signing layer's reduction asks for at most one signature for each hand-off

The layer's forger of the online game starts at most one attempt for each hand-off (`startsFew`), the wrapped forger starts
no more (`Online.startsFew`), and the forger of the stock signer asks for at most one signature for each attempt
(`GyreHelped.asks`). -/
namespace GyreHelped.Layer

/-- **At most one signature for each hand-off.** -/
theorem asks (H : Common.Bytes → Common.Out) (expandA : Common.Rho → Common.Mat) : Asks H expandA :=
  fun lock N T n Q L B hB pk =>
    GyreHelped.asks H expandA n L _ (Online.startsFew H expandA n _ (startsFew H expandA lock N T n Q B hB)) pk

end GyreHelped.Layer
