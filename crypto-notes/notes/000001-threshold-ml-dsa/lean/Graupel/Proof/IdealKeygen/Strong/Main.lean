import Graupel.Proof.IdealKeygen.Strong.Answered
import Graupel.Proof.IdealKeygen.Strong.Clear
import Graupel.Proof.IdealKeygen.Strong.Known
import Graupel.Proof.IdealKeygen.Strong.Mirrors
import Graupel.Proof.IdealKeygen.Strong.Mus
import Graupel.Proof.IdealKeygen.Strong.Rows
import Graupel.Proof.IdealKeygen.Strong.Solvers
import Graupel.Proof.IdealKeygen.Strong.Sounds
import Graupel.Proof.IdealKeygen.Strong.Split
import Graupel.Proof.IdealKeygen.Strong.Turn
import Graupel.Proof.IdealKeygen.Strong.Waits
import Graupel.Proof.Tamper.Strong.Main
/-! # Graupel after the ideal key generation: the strong form by points, proved -/
namespace Graupel.IdealKeygen.Strong
theorem hops : Hops :=
  ⟨split, outer_le, mus, mirrors, waits, agrees, freshly, avoids, relays, hop5, sounds, known, rows, turn, Tamper.Strong.low⟩
end Graupel.IdealKeygen.Strong
