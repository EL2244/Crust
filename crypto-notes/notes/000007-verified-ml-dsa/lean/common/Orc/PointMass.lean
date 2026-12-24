import Orc.Point
import Game.Answers
import Orc.EnvDef
/-! The chance of one value of the oracle. -/
namespace MlDsa.Cover
open Skel
open MlDsa.Spec Classical
open Problems (Y Env Rho bytesOf upd tab unifT)

def pY : Rat := 1 / 2 ^ 512
end MlDsa.Cover
