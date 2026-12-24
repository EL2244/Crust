import ExactSeeds.SlotBatch.Witness.StockPart
/-! # The signer on slots: a signature under a stock key within the cap on runs -/
namespace ExactSeeds.SlotBatch
theorem signsStockPart : Joined.SignsStockPart := Joined.Witness.StockPart.signsStockPart
end ExactSeeds.SlotBatch
