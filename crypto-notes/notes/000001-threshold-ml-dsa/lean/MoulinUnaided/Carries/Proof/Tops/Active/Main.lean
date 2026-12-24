import MoulinUnaided.Active.Main
import MoulinUnaided.Carries.Proof.Active.Counts
import MoulinUnaided.Carries.Proof.Active.EngineForgets
import MoulinUnaided.Carries.Proof.Active.EngineGuard
import MoulinUnaided.Carries.Proof.Active.GameCalls
import MoulinUnaided.Carries.Proof.Active.Sides
import MoulinUnaided.Carries.Proof.Active.Ties
/-! # The theorems on unaided Moulin with an active network in the exchange of keys -/
namespace MoulinUnaided
open Common.Channels

theorem engine_forgetsC : EngineWire.ForgetsC := EngineWire.forgetsC
theorem engine_apart_compilesC : EngineWire.Apart.CompilesC := EngineWire.Apart.compilesC
theorem active_tiesC : Active.TiesC := Active.tiesC engine_forgetsC named_readers
attribute [local irreducible] readGame in
theorem active_own_sideC : Active.OwnSideC := Active.sides_fitC named_readers engine_forgetsC
theorem active_to_schemeC : Active.ToSchemeC := Active.toSchemeC crossed_keys named_readers engine_forgetsC apart_realizes
  (Active.onBoardC Joined.noName apart_same_calls) (Active.askingC apart_same_calls) engine_apart_compilesC engine_gives joined_translates
theorem active_countsC : Active.CountedC := Active.countedC apart_same_calls engine_apart_moves
theorem active_solversC : Active.SolversC := Active.solversC crossed_solvers
theorem active_secureC : Active.SecureC := Active.secureC active_to_schemeC active_countsC (composes Moulin.IdealSigner.secure_classical)
theorem active_numbersC : Active.FigureC := Active.figure_ofC active_to_schemeC active_countsC (composes Moulin.IdealSigner.secure_classical)
  real_numbers crossed_priced crossed_numbers
end MoulinUnaided
