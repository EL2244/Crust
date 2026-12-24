import Rime.BoundSessions.Proof.KeyGeneration.Box
import Rime.BoundSessions.Statement.AgreementVerdict
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box' named)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Cell Cell.law Op Op.Reply answer base read)
end Rime.BoundSessions.Agreement.Keygen
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G}
variable (C' : PieceSet G) (ld : Party G) (lv : ℕ) (s : Box' T)

def boxed (T : Signer G) (c : Event) : Game Unit (Op.Reply (T := T)) (Option Dealt.Output) :=
  Game.on (laws Ora.law Cell.law) (V := Below T)
    (do let x ← sample (unif (Key × Dig × Mat))
        pure ((), (⟨x.1, x.2.1, x.2.2, none, [], fun _ => none, [], none, [], none, fun _ => none, none, none, fun _ _ => none, [], [], [],
          none, none, none, none, none, fun _ => none, [], [], [], none, fun _ => T.empty, [], false, false⟩ : Box' T)))
    (answer C' ld lv) fun o s => if s.won then pure true else if s.lost then pure false else
      match o, s.group with
      | some o, some g => verdict T c (fun y => base (.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
      | _, _ => pure false
end Rime.BoundSessions.Agreement.Keygen
