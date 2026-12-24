import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Whole.Steps
noncomputable section
namespace Moulin.Proof.Joint
open Shared.Games Common MoulinUnaided.Box
open Common (Sends)
def signing (G : Setup) (Y ε : ℝ) : ℝ :=
  G.R * (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + ε) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ))
end Moulin.Proof.Joint
