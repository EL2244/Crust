import MoulinHelped.LateNames.Light.More
/-! # The theorems on the light simulator and on circuits with late names -/
namespace MoulinHelped.LateNames
open MoulinMajority
theorem light_solvers : LightSimulator.ServesLate := LightSimulator.servesLate
theorem light_solvers_are_algorithms : LightSimulator.AlgorithmsLate := LightSimulator.algorithmsLate
theorem heavy_serves : LightSimulator.HeavyServes := LightSimulator.heavyServes
theorem light_forger : LightSimulator.SameAdvantage := LightSimulator.sameAdvantage
theorem forger_in_bound : ForgerInBound := LightSimulator.forgerIn
theorem finder_in_bound : FinderInBound := LightSimulator.finderIn
end MoulinHelped.LateNames
