import Graupel.Statement.Reductions.Ciphertexts
noncomputable section
namespace Graupel.Proof.Up.Held
open Classical Common Real
open Common (Gains Sends)
open Graupel.Proof.Sign (Engine Caps Public Output)

def passed (v : Gains) (M : ℕ) : Gains := (v.under id (3 * (M + 2))).under id (133 * (M + 4))

end Graupel.Proof.Up.Held
