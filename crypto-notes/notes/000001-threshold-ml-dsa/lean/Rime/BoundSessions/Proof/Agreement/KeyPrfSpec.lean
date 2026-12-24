import Rime.BoundSessions.Proof.Agreement.KeyKemSpec
import Rime.BoundSessions.Proof.KeyGeneration.PrfSpec
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Cell Cell.law ToPrf boxFirst kemSide prfAnswer)
end Rime.BoundSessions.Agreement.Keygen
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G}
variable (C' : PieceSet G) (ld : Party G)
def toPrf (T : Signer G) (c : Event) (C' : PieceSet G) (ld : Party G) : ToPrf T where
  σ := Box' T
  Z := Ora T ⊕ Cell G
  V := Below T
  ν := laws Ora.law Cell.law
  first _ := kemSide (boxFirst T)
  host := prfAnswer C' ld
  last o s := kemSide (boxLast c o s)
end Rime.BoundSessions.Agreement.Keygen
