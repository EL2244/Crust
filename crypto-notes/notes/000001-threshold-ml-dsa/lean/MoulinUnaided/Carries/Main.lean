import MoulinUnaided.Carries.Proof.EngineTopsMore
import MoulinUnaided.Carries.Proof.JoinedTopsMore
import MoulinUnaided.Carries.Proof.Refused.Active.Proof
import MoulinUnaided.Carries.Proof.Refused.Joined.ProofMore
import MoulinUnaided.Carries.Proof.Refused.Larger
import MoulinUnaided.Carries.Proof.Refused.Solvers.Proof
import MoulinUnaided.Carries.Proof.Tops.Active.Played
import MoulinUnaided.Carries.Proof.Tops.Active.Reshared
import MoulinUnaided.Carries.Proof.Tops.Active.Stops
import MoulinUnaided.Carries.Proof.Tops.EngineWire.Main
import MoulinUnaided.Carries.Proof.Tops.OneKey.Played
/-! # The theorems on the lattice engine with products by carries -/
namespace MoulinUnaided.Carries

theorem realizes : Engine.ClaimC := engine_realizesC
theorem realizes_drawn : Engine.ClaimDrawnC := engine_realizes_drawnC
theorem realizes_shared : Engine.ClaimSharedC := engine_realizes_sharedC
theorem realizes_shared_drawn : Engine.ClaimSharedDrawnC := engine_realizes_shared_drawnC
theorem padded_realizes : EngineWire.PaddedRealizesC := padded_realizesC
theorem whole_realizes : EngineWire.WholeRealizesC := whole_realizesC
theorem to_scheme : Joined.ToSchemeC := joined_to_schemeC
theorem to_signer : Joined.ToSignerC := joined_to_signerC
theorem counts : Joined.CountedC := joined_countsC
theorem secure : Joined.SecureC := joined_secureC
theorem secure_unvoided : Joined.Refused.SecureC := joined_secureBornC
theorem quantum_born : Joined.Quantum.PlayedC := joined_bornC
theorem quantum_lifted : Joined.Quantum.LiftedC := joined_liftedC
theorem quantum_solvers : Joined.Quantum.SolversC := joined_solversC
theorem quantum : Joined.Quantum.SecureC := joined_quantumC
theorem quantum_figure : Joined.Quantum.FigureC := joined_figureC
theorem quantum_unvoided : Joined.Quantum.Refused.SecureC := joined_quantumBornC
theorem quantum_born_unvoided : Joined.Quantum.Refused.PlayedC := joined_bornBornC
theorem quantum_solvers_unvoided : Joined.Quantum.Refused.SolversC := joined_solversBornC
theorem quantum_figure_unvoided : Joined.Quantum.Refused.FigureC := joined_figureBornC
theorem many_one_key : Joined.Many.OneKeyC := many_one_keyC
theorem many_secure : Joined.Many.SecureC := many_secureC
theorem many_quantum : Joined.Many.QuantumSecureC := many_quantumC
theorem many_secure_unvoided : Joined.Many.Refused.SecureC := many_secureBornC
theorem many_quantum_unvoided : Joined.Many.Refused.QuantumSecureC := many_quantumBornC
theorem engine_forgets : EngineWire.ForgetsC := engine_forgetsC
theorem active_ties : Active.TiesC := active_tiesC
attribute [local irreducible] Common.Channels.readGame in
theorem active_own_side : Active.OwnSideC := active_own_sideC
theorem active_to_scheme : Active.ToSchemeC := active_to_schemeC
theorem active_counts : Active.CountedC := active_countsC
theorem active_solvers : Active.SolversC := active_solversC
theorem active_secure : Active.SecureC := active_secureC
theorem active_numbers : Active.FigureC := active_numbersC
theorem active_secure_unvoided : Active.Refused.SecureC := active_secureBornC
theorem active_numbers_unvoided : Active.Refused.FigureC := active_numbersBornC
theorem active_solvers_unvoided : Active.Refused.SolversC := active_solversBornC
theorem larger : Larger := largerC
theorem active_passes : Active.Played.PassesC := active_passesC
theorem active_meets : Active.Played.MeetsC := active_meetsC
theorem active_goes : Active.Played.GoesC := active_goesC
theorem active_suits : Active.Played.SuitsC := active_suitsC
theorem active_stops : Active.Played.StopsC := active_stopsC
theorem active_reshares : Active.Reshared.PassesC := active_resharesC
theorem active_reshare_needs : Active.Reshared.NeededC := active_reshare_needsC
theorem uncut_passes : EngineWire.Apart.Witness.PassesC := uncut_passesC
theorem cut_stops : EngineWire.Apart.Witness.StopsC := cut_stopsC
theorem network_plays : EngineWire.Played.RelayedC := network_playsC
theorem network_reshares : EngineWire.Played.RehandedC := network_resharesC
theorem whole_delivers : OneKey.Played.DeliversC := whole_deliversC
theorem whole_forced : OneKey.Played.ForcedC := whole_forcedC
theorem whole_needed : OneKey.Played.NeededC := whole_neededC
theorem whole_watched : OneKey.Played.WatchedC := whole_watchedC
end MoulinUnaided.Carries
