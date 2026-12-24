import OnProgram.Code
import Signer.Game
import Lang.LinkDef
/-! The program of each entry, and the list that is printed. -/
namespace MlDsa.OnProgram

def entry : Signer.Entry → Lang.Proc
  | .keygen => PCode.keygen
  | .sign false false => PCode.sign
  | .sign false true => PCode.sign_mu
  | .sign true false => PCode.quick
  | .sign true true => PCode.quick_mu
def entries : List Lang.Proc := [PCode.keygen, PCode.sign, PCode.sign_mu, PCode.quick, PCode.quick_mu, PCode.verify]
def shipped : List Lang.Proc := entries.map (·.link)
end MlDsa.OnProgram
