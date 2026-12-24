import MoulinMajority.Proof.AllKeys.PoolLink
namespace MoulinMajority.AllKeys
theorem pools : Pools := Totals.pools_holds
theorem counts : Counts := Totals.counts_holds
end MoulinMajority.AllKeys
