import MoulinCores.Proof.Engine.First.CoreSim
import MoulinCores.Proof.Engine.Outputs
import MoulinCores.Proof.Engine.LawNonces
import MoulinCores.Proof.Engine.LawKits
import MoulinCores.Proof.Engine.LawCores
import MoulinCores.Proof.Engine.SimSmall
import MoulinCores.Proof.Engine.SimStart
import MoulinCores.Proof.Engine.SimEnter
import MoulinCores.Proof.Engine.SimEngine
import MoulinCores.Proof.Engine.SimCollect

/-! # The two sides agree for all callers, with no hypothesis -/
namespace MoulinCores.Run

theorem coreSim_holds [Draws] : CoreSim := coreSim simFirst simHash simSmall (simStart valuesOut lawNonces lawKits)
  (simEnter lawCores valuesTerms valuesOut) (simEngine valuesShown valuesTerms) (simCollect valuesShown valuesOut) (simLate valuesShown valuesOut)
  valuesShown valuesOut valuesLoose

end MoulinCores.Run
