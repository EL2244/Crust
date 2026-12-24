import Sylvanite.Spec.Math.Tokens.Message
import Sylvanite.Spec.Math.Tokens.DirModel
/-! The parsers of the stored records: held tokens, the wallet and the list of times. -/
namespace Sylvanite.Tok.Rec
open Dir

def getHeld : Parser (Token × Bytes × ℕ) := fun b =>
  (getToken b).bind fun t => (getVec 2 t.2).bind fun e => (getBe 8 e.2).bind fun n =>
    if e.1.length ≤ 256 then some ((t.1, e.1, n.1), n.2) else none
def getWallet : Parser (ℕ × List (Token × Bytes × ℕ)) := fun b =>
  (getBe 8 b).bind fun v => (getList 1024 getHeld v.2).map fun h => ((v.1, h.1), h.2)

def readWallet (b : Bytes) : Option (ℕ × List (Token × Bytes × ℕ)) := if b = [] then some (0, []) else whole getWallet b
def readTimes (b : Bytes) : Option (List ℕ) := if b = [] then some [] else whole (getList 1024 (getBe 8)) b

end Sylvanite.Tok.Rec
