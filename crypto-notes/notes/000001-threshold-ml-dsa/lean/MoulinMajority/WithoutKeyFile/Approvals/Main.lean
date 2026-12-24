import MoulinMajority.WithoutKeyFile.Approvals.Proof.Ends
import MoulinMajority.WithoutKeyFile.Approvals.Proof.Ledger
/-! # The theorems -/
namespace MoulinMajority.WithoutKeyFile.Approvals.Main
theorem given : Exact.Given := Exact.given
theorem given_counts : Exact.GivenCounts := Exact.givenCounts
theorem given_fires : Exact.Fires := Exact.fires
theorem given_reads : Exact.Reads := Exact.reads
theorem counted : Exact.Counted := Exact.counted
theorem counts : Exact.Counts := Exact.counts
theorem named : Exact.Named := Exact.named
theorem descends : Exact.Descends := Exact.descends
theorem names_fire : Exact.NamesFire := Exact.namesFire
theorem one_key : Exact.OneKey := Exact.oneKey
end MoulinMajority.WithoutKeyFile.Approvals.Main
