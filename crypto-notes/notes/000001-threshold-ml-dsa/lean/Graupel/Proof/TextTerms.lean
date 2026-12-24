import Graupel.Statement.Reductions.Ciphertexts
import Graupel.Statement.Reductions.Commitments
noncomputable section
namespace Graupel.Proof.Text
open Classical Finset Function Common Graupel.Proof.Up
open Graupel (Key)
open Graupel.Proof.Sign (Engine Caps)

abbrev Chains (n : ℕ) := Fin n → Fin 20 → Fin 16 → Fin 256
def chained (d : NoiseDraw) {n : ℕ} [NeZero n] (v : Chains n) (p : ℕ) : ℤ :=
  ∑ j : Fin 20, (NoiseDraw.weights d).getD j 0 * tableScan (v (.ofNat n p) j)

end Graupel.Proof.Text
