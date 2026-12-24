import Sylvanite.Spec.Math.Tokens.Parse
import Sylvanite.Spec.Tokens.Base64
/-! The parsers of the messages, and the names of origins: `bare` and `AllowsOrigin`. -/
namespace Sylvanite.Tok

def getToken : Parser Token := fun b =>
  (getBe 2 b).bind fun k => (getN 32 k.2).bind fun n => (getN 32 n.2).bind fun d => (getN 32 d.2).bind fun i =>
    (getN num(digestBytes) i.2).map fun a => (⟨k.1, n.1, d.1, i.1, a.1⟩, a.2)

def getResponse (k : Kind) : Parser (Option Bytes) := fun b =>
  (getBe 1 b).bind fun p => if p.1 = 0 then some (none, p.2) else
    (getBe 2 p.2).bind fun v => (getN k.response v.2).bind fun r =>
      if p.1 = 1 ∧ v.1 = k.value then some (some r.1, r.2) else none

def getResponses : List Kind → Parser (List (Option Bytes))
  | [], b => some ([], b)
  | k :: ks, b => (getResponse k b).bind fun x => (getResponses ks x.2).map fun y => (x.1 :: y.1, y.2)

def readResponses (ks : List Kind) (b : Bytes) : Option (List (Option Bytes)) :=
  (whole getVar b).bind (whole (getResponses ks))

/-! ### Names -/

/-- The name without ":443", in lower case. -/
def bare (s : Bytes) : Bytes :=
  lower (if ascii ":443" <:+ s then s.take (s.length - 4) else s)

/-- Whether the origin with this name may send a challenge with this origin_info. -/
def AllowsOrigin (info name : Bytes) : Prop := info = [] ∨ ∃ s ∈ names info, bare s = bare name

end Sylvanite.Tok
