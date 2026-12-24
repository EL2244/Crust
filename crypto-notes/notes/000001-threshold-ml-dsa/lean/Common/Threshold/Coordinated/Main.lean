import Common.Threshold.Proof.Delivers
/-! # The theorems on an honest coordinator beside any scheme -/
namespace Common.Threshold
theorem coordinator_adds_nothing : CoordinatorAddsNothing := Coordinated.addsNothing
theorem coordinator_delivers : CoordinatorDelivers := Coordinated.delivers
theorem strip_counts : StripCounts := Coordinated.stripCounts
end Common.Threshold
