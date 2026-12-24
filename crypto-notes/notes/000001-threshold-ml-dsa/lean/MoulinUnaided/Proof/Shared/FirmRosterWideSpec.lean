import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Whole.Pairwise.Prf
import MoulinUnaided.Whole.Steps
noncomputable section
namespace MoulinUnaided.Whole.Committees.Firm.Wide
open Classical Shared.Games Common MoulinUnaided.Box
open Common (Gains Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def forging (G : Setup) (Y : ℝ) : ℝ :=
  G.R * (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 253) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ))
end MoulinUnaided.Whole.Committees.Firm.Wide
