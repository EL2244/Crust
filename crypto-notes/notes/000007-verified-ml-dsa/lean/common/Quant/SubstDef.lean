import Quant.CellsDef
import Quant.Stmt
import Orc.Point
import Orc.EnvDef
import Lang.EraseDef
/-! The points of ExpandA and SampleInBall among the points of the oracle. -/
namespace MlDsa.Quant
open Skel
open Skel.Q MlDsa.Spec MlDsa.Cover Classical
open Problems (Y Env Rho bytesOf tab)

/-- The points of ExpandA and SampleInBall. -/
def held (p : XQ) : Bool := (Orc.known ⟨fun _ _ _ => 0, fun _ _ => 0⟩ (fun _ => []) p).isSome
end MlDsa.Quant
