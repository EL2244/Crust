import MoulinCores.Main
import MoulinCores.Proof.Engine.Early.Whole
import MoulinCores.Proof.Engine.Early.Rounds

/-! # Serac: the bound on the engine with early calls for weights -/
namespace MoulinCores.Main

theorem redeems : Wire.Redeems := Wire.redeems
theorem earlyOnEngine : Run.EarlyOnEngine := Run.earlyOnEngine_of programsGood SeedEngine.realizes joinedSecond joinedCounts
theorem anytimeOnEngine : Run.AnytimeOnEngine := Run.anytimeOnEngine_of earlyOnEngine
theorem readyInTime : Run.ReadyInTime := Run.readyInTime

end MoulinCores.Main
