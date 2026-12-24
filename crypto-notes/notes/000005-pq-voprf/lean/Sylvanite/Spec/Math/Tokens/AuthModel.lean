import Sylvanite.Spec.Math.Tokens.Fields
import Sylvanite.Spec.Math.Tokens.JsonModel
/-! A model of the readers in auth.rs. -/
namespace Sylvanite.Tok
namespace Auth

noncomputable def Slot.decoded : Slot → Option (Option Bytes)
  | .absent => some none
  | .one v => (unb64 v).map some
  | .many => none

noncomputable def Slot.required (s : Slot) : Option Bytes := s.decoded.join

def Slot.number : Slot → Option (Option ℕ)
  | .absent => some none
  | .one v => (parseDecimal v).map some
  | .many => none

open Classical in
noncomputable def Slot.ext (s : Slot) (tagged : Bool) : Option Bytes :=
  if tagged then s.decoded.bind fun o => o.elim (some []) fun b => if IsExtensions b then some b else none
  else some []

noncomputable def Params.offer (p : Params) : Option Offer :=
  p.challenge.required.bind fun b => (decodeBy Challenge.WF Challenge.enc b).bind fun c =>
    p.tokenKey.decoded.bind fun k => p.maxAge.number.bind fun a =>
      (p.extensions.ext ((kind c.kind).any (·.tagged))).map fun e => ⟨c, k, a, e⟩

end Auth

/-- The well-formed challenges in a WWW-Authenticate value. -/
noncomputable def readOffers (field : Bytes) : List Offer :=
  if field.length ≤ 2 ^ 20 then (Auth.items field).filterMap Auth.Params.offer else []

end Sylvanite.Tok
