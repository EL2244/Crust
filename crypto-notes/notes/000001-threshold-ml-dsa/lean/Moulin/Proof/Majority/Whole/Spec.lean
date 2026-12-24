import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Moulin.Proof.Majority.Game
import Moulin.Proof.Majority.Text.Spec
import MoulinUnaided.Layout.Join
open MoulinUnaided.Layout
noncomputable section
namespace Moulin.Proof.Major
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine.Maj (Rules Move)
open Moulin.Engine (Piece)
open Common (Layer Gains Nothing Sends onBelow)
open Moulin.Proof.Box (X)
variable (G : Setup) (nb : ℕ)

def rules : Rules (eng G) := ⟨nb, textPlan placing G.cls⟩

end Moulin.Proof.Major
