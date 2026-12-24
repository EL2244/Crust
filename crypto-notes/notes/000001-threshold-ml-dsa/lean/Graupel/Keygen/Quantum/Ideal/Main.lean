import Graupel.Keygen.Quantum.Proof.Ideal.Join
import Graupel.Keygen.Quantum.Proof.Ideal.ToIdeal
import Graupel.Keygen.Quantum.Proof.Opens
import Graupel.Keygen.Quantum.Proof.Factors
import Graupel.Keygen.Quantum.Proof.Programs
/-! # Graupel with no dealer on ideal channels, against quantum adversaries: top theorems -/
namespace Graupel.Keygen.Quantum.Ideal.Main

theorem lifts : Lifts := Quantum.lifts
theorem programs : Programs := Quantum.programs
theorem usual : Usual := Quantum.usual
theorem opens : Opens := Quantum.opens
theorem factors : Factors := Quantum.factors
theorem to_ideal : ToIdeal := toIdeal
theorem unforgeable : Unforgeable := Ideal.unforgeable to_ideal
theorem from_standard : FromStandard := fromStandard to_ideal
theorem played : Played := Ideal.played
theorem covers : Covers := Ideal.covers
theorem named : Named := Ideal.named
theorem solvers : Solvers := Ideal.solvers
theorem behind : Behind := Ideal.behind
theorem figure : Figure := checks_small
end Graupel.Keygen.Quantum.Ideal.Main
