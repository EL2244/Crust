import DealtWrap.Protocol.Proof.All
import DealtWrap.Protocol.Proof.SecondKey
/-! # The dealt wrap with whole responses: the theorems -/
namespace DealtWrap.Protocol.Main

theorem reduces : Reduces := Protocol.reduces
theorem counts : Counts := Protocol.counts
theorem unforgeable : Unforgeable := unforgeable_of reduces
theorem secondRare : SecondRare := Protocol.secondRare
theorem secondMean : SecondMean := Protocol.secondMean
theorem sizes : Sizes := Protocol.sizes
end DealtWrap.Protocol.Main
