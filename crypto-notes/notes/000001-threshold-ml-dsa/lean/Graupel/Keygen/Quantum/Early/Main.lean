import Graupel.Keygen.Quantum.Proof.Early.Named
import Graupel.Keygen.Quantum.Proof.Early.MidTop
import Graupel.Keygen.Quantum.Proof.Early.Flat
import Graupel.Keygen.Quantum.Proof.Tosses.All
import Graupel.Keygen.Quantum.Proof.Tosses.Ties
import Graupel.Keygen.Quantum.Proof.Tosses.Played
import Graupel.Keygen.Quantum.Proof.Opens
import Graupel.Keygen.Quantum.Proof.Figures
/-! # Rounds 0 to 22 on real messages, against quantum adversaries: top theorems -/
namespace Graupel.Keygen.Quantum.Early.Main
open MoulinUnaided.EngineWire.Tosses

theorem tosses_tie : Lifted.Ties := Lifted.ties
theorem tosses : Lifted.Claim := Lifted.claim opens
theorem tosses_played : Lifted.Played := Lifted.played
theorem flat : Flats := fun _ _ => Early.flat
theorem compiles : Compiles := Early.compiles middle tosses tosses_tie flat
theorem named : Named := Early.named
theorem figure : Figure := Early.figure
end Graupel.Keygen.Quantum.Early.Main
