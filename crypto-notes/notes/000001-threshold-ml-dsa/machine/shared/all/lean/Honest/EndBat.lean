import Honest.BEnd
import Honest.FBat
import Honest.PTrue
/-! Honest batches. -/
namespace Threshold.Moulin.Hon
theorem batch_spec : Batch := batch_ok E2E.Hon.trueP
/-- **An honest batch, on the program text.** -/
theorem honest_batch : BatchC := batchC batch_spec
end Threshold.Moulin.Hon
