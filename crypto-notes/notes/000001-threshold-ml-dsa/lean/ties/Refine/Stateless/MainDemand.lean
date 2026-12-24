import Refine.Stateless.Main
import Refine.Stateless.Proof.Forger.Demand
import Refine.Stateless.Proof.Sources
/-! # The program for the MAC that draws on demand, and the sources of the game's tables -/
namespace Refine.Stateless
theorem secureOnDemand : Code.SecureOnDemand := Code.Demand.secureOnDemand_of macForged securePrf
theorem sources : Sources := Streamed.sources
end Refine.Stateless
