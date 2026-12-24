import Sylvanite.Spec.Math.Final.Setting
import Sylvanite.Spec.Math.Final.TransferVia
/-! The condition that the client proof uses no string of the KDF's kind. -/
open ENNReal
namespace Sylvanite.Final
open Model Bridge Privacy
open Sylvanite.Comp hiding pure

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
namespace Setting

/-- The client proof uses no string with the KDF's fifth byte. -/
def KdfApart : Prop := ∀ x, kindOf (T.E.cl.enc x) ≠ 0x61

end Setting
end Sylvanite.Final
