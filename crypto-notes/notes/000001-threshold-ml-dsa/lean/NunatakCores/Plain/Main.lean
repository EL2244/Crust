import NunatakCores.Plain.Proof.Local.Order
import NunatakCores.Plain.Proof.Local.Meets
import NunatakCores.Plain.Proof.Store.Arced
import NunatakCores.Plain.Proof.Numbers
import NunatakCores.Plain.Proof.Many
/-! # Cores with the hash left alone: the theorems -/
namespace NunatakCores.Plain.Main

theorem rounding : Rounding := Plain.rounding
theorem behind : Behind := Plain.behind
theorem stockPass : StockPass := Plain.stockPass
theorem meets : Meets := Plain.meets
theorem probes : Probes := Plain.probes
theorem ditherShown : DitherShown := Plain.ditherShown
theorem widens : Widens := Plain.widens
theorem detached : Detached := detachedClaim probes (Store.stepBlind rounding)
theorem unforgeable : Unforgeable :=
  unforgeable_of meets (detachPhase behind probes (Store.stepRedraw rounding) (Store.stepBlind rounding)) (stepLate rounding behind) stepStarts
theorem inNumbers : InNumbers := Plain.inNumbers unforgeable
theorem ownInstance : OwnInstance := Plain.ownInstance widens
theorem asks : Asks := asks_of stepStarts
theorem oneReader : OneReader := Plain.oneReader
theorem signersUnforgeable : SignersUnforgeable := Plain.signersUnforgeable oneReader unforgeable

end NunatakCores.Plain.Main
