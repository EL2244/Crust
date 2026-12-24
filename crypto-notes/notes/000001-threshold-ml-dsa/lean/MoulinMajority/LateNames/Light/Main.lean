import MoulinMajority.LateNames.Light.Proof
/-! # The theorem on the light simulator with late names -/
namespace MoulinMajority.LateNames
theorem light_solvers : LightSimulator.ServesLate := LightSimulator.servesLate
theorem light_solvers_are_algorithms : LightSimulator.AlgorithmsLate := LightSimulator.algorithmsLate
theorem light_forger : LightSimulator.SameAdvantage := LightSimulator.sameAdvantage
end MoulinMajority.LateNames
