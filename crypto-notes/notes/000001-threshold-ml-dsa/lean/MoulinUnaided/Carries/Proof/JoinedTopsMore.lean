import MoulinUnaided.Carries.Proof.Joined.ManyQuantum
import MoulinUnaided.Carries.Proof.JoinedTops
namespace MoulinUnaided

theorem joined_bornC : Joined.Quantum.PlayedC := Joined.Quantum.playedC
theorem joined_liftedC : Joined.Quantum.LiftedC := Joined.Quantum.liftedClaimC
theorem joined_solversC : Joined.Quantum.SolversC := Joined.Quantum.solversC
theorem joined_quantumC : Joined.Quantum.SecureC :=
  Joined.Quantum.secureC joined_to_schemeC (Quantum.Main.composes Moulin.IdealSigner.secure_quantum).1
theorem joined_figureC : Joined.Quantum.FigureC := Joined.Quantum.figureC joined_to_schemeC
  ((Quantum.Main.composes Moulin.IdealSigner.secure_quantum).2.2 Moulin.IdealSigner.in_numbers)
theorem many_one_keyC : Joined.Many.OneKeyC := Joined.Many.oneKeyC engine_gives
theorem many_secureC : Joined.Many.SecureC :=
  Joined.Many.secureC engine_gives many_translates (Many.Main.composes Moulin.IdealSigner.secure_classical)
theorem many_quantumC : Joined.Many.QuantumSecureC :=
  Joined.Many.quantumSecureC engine_gives many_translates (Many.Main.quantum_composes Moulin.IdealSigner.secure_quantum)
end MoulinUnaided
