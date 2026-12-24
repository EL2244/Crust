import Rime.BoundSessions.Proof.Agreement.KeyBox
import Rime.BoundSessions.Proof.Agreement.OldKeyNameAct
import Rime.BoundSessions.Proof.KeyGeneration.NameAct
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box' begin via_call)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Cell Cell.law Low answer base)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.NP
export Rime.Keygen.NP (initial)
end Rime.BoundSessions.Agreement.Keygen.NP
namespace Rime.BoundSessions.Agreement.Keygen.NP
export Rime.BoundSessions.Keygen.NP (Route)
end Rime.BoundSessions.Agreement.Keygen.NP
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} {r r' : Route T V} {C' : PieceSet G} {ld : Party G} {lv lv' : ℕ}
  {s : Box' T}
def ending (T : Signer G) (c : Event) (o : Option Dealt.Output) (s : Box' T) : Low T Bool :=
  if s.won then pure true else if s.lost then pure false else
    match o, s.group with
    | some o, some g => verdict T c (fun y => base (.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
    | _, _ => pure false
theorem boxed_eq (c : Event) : boxed C' ld lv T c =
    Game.on (laws Ora.law Cell.law) (V := Below T) (begin (unif _) (initial T)) (answer C' ld lv) (ending T c) := rfl
theorem ending_via (h : ∀ y, r (.inl (.f y)) = r' (.inl (.f y))) (c : Event) (o : Option Dealt.Output) :
    (ending T c o s).via r = (ending T c o s).via r' := by
  unfold ending; split; · rfl
  split; · rfl
  split
  · rw [verdict_via, verdict_via]; congr 1; funext y; exact (via_call ..).trans ((h y).trans (via_call ..).symm)
  · rfl
end Rime.BoundSessions.Agreement.Keygen.NP
