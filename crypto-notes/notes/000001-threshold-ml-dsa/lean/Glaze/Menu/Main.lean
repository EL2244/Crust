import Glaze.Menu.Proof.Signs
import Glaze.Menu.Proof.Readers
import Glaze.Menu.Proof.Free
import Glaze.Menu.Proof.Sums
import Glaze.Menu.Proof.Lane
/-! # Glaze by the number present, single lemmas and steps: the theorems -/
namespace Glaze.Menu.Main

/-- Opened sums read offsets and other copies alone. -/
theorem sums : SumsClaim := sumsClaim
/-- The printed numbers meet the identity on sums. -/
theorem printed : ClassesClaim := classesClaim
/-- Place by place, a free value is drawn apart from its sample. -/
theorem step : StepClaim := stepClaim
/-- A free value is apart from all that shows, while no message reads it or a pick that may hold it. -/
theorem unread : UntilClaim := untilClaim
/-- On places fixed ahead, free values are uniform and apart from all samples. -/
theorem free : FreeClaim := freeClaim
/-- The lengths of samples. -/
theorem free_lengths : FreeLengths := freeLengths
/-- The rule of a lane lowers the rank. -/
theorem rule : RuleClaim := ruleClaim
/-- The forms fit the spare slots. -/
theorem slots : SlotsClaim := slotsClaim
/-- The gap of a lane, and the chance of a miss. -/
theorem lane : WiredLaneClaim := wiredLaneClaim
/-- A false opening passes rarely. -/
theorem pass : PassClaim := passClaim
/-- Signs under normal values. -/
theorem signs : SignsClaim := signsClaim
/-- Some coalition holds all readers. -/
theorem readers : ReadersClaim := readersClaim
/-- The same with no cap on the number of readers. -/
theorem readers_mean : MeanClaim := meanClaim
/-- Fixed sets of readers. -/
theorem fixed : FixedClaim := fixedClaim
/-- The figures for 15 readers. -/
theorem reader_figures : ReaderFigures := readerFigures

end Glaze.Menu.Main
