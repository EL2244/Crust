import MoulinMajority.Counted.Proof.Forgery.RelayTop
noncomputable section
namespace MoulinMajority.Counted.Forgery
open MoulinMajority MoulinMajority.Counted.Programs
variable {G : Setup} (k : Kit G)
theorem relay_cert : RelayCert k (2 ^ 21) relayPrices relayStart relaySeat := Relay.Whole.cert k
end MoulinMajority.Counted.Forgery
