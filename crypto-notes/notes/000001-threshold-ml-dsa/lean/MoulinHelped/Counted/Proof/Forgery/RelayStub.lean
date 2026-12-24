import MoulinHelped.Counted.Proof.Forgery.RelayTop
noncomputable section
namespace MoulinHelped.Counted.Forgery
open MoulinHelped MoulinHelped.Counted.Programs
variable {G : Setup} (k : Kit G)
theorem relay_cert : RelayCert k (2 ^ 21) relayPrices relayStart relaySeat := Relay.Whole.cert k
end MoulinHelped.Counted.Forgery
