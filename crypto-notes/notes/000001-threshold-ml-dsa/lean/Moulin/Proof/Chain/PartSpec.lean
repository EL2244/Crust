import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Whole.Steps
noncomputable section
namespace Moulin.Proof.Part
open Shared.Games Common
open Common (Gains Sends)
open MoulinUnaided.Box (Setup)
variable {G : Setup}

def signing (G : Setup) (Y : ℝ) : ℝ :=
  G.R * (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ))
end Moulin.Proof.Part
