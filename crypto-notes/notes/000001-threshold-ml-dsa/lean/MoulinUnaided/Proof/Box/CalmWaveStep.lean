import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Box.Base
open Moulin
noncomputable section
namespace MoulinUnaided.Box.Calm
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal)
open Moulin.Proof.Box (Ora X)
variable
  {d : Auth Fp} {dw : Tn → Fin 768 → Fp}

def gating (row : Proof.Row) (d : KeyVec Fp) (dw : Fin 768 → Fp) (y : Fin 256 → F) (t : Ready) (ch : Chal) : Tested :=
  ⟨∑ g, (digitLine (t.rows.digit g) dw g).sigma (y g), testLine t.rows.test row ch d, t.rows.cell, t.rows.cover, t.y1⟩

end MoulinUnaided.Box.Calm
