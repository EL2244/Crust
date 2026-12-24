import Rime.BoundSessions.Proof.Agreement.KeyPlan
import Rime.BoundSessions.Proof.KeyGeneration.KemSpec
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Cell Cell.law Low ToKem base boxFirst kemAnswer kemSide toPairing)
end Rime.BoundSessions.Agreement.Keygen
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G}
variable (C' : PieceSet G) (ld : Party G) (s : Box' T)
def boxLast (c : Event) (o : Option Dealt.Output) (s : Box' T) : Low T Bool := if s.won then pure true else if s.lost then pure false else
  match o, s.group with
  | some o, some g => verdict T c (fun y => base (.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
  | _, _ => pure false
def toKem (T : Signer G) (c : Event) (C' : PieceSet G) (ld : Party G) : ToKem T where
  σ := Box' T
  Z := Ora T ⊕ Cell G
  V := Below T
  ν := laws Ora.law Cell.law
  first _ := kemSide (boxFirst T)
  host x s := (kemAnswer C' ld x s).via toPairing
  last o s := kemSide (boxLast c o s)
end Rime.BoundSessions.Agreement.Keygen
