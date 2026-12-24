import Refine.MoulinCore.Proof.Encode.Math
import Refine.MoulinCore.Proof.Stream.Kept
import Refine.MoulinCore.Statement.Standard
namespace Refine.MoulinCore.Keccak
open Refine.Moulin
open moulin_core (Xof)

/-- The translated stream is formed and gives the bytes t from now on. -/
def Flows (s : moulin_core_hash.hash.Stream) (t : Xof) : Prop := Formed s ∧ StreamIs (read s) t
end Refine.MoulinCore.Keccak
