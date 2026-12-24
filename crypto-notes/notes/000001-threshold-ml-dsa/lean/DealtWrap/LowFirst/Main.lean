import DealtWrap.LowFirst.Proof.All
/-! # The dealt wrap in both forms: the theorems -/
namespace DealtWrap.LowFirst.Main

theorem reduces : Reduces := LowFirst.reduces
theorem counts : Counts := LowFirst.counts
theorem unforgeable : Unforgeable := unforgeable_of reduces
theorem asks : Asks := LowFirst.asks
theorem uniformExpand : UniformExpand := uniformExpand_of unforgeable
end DealtWrap.LowFirst.Main
