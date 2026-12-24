import Rime.BoundSessions.Statement.AgreementVerdict
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Agreement
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G}
def dealt (T : Signer G) (c : Event) (C' : PieceSet G) : Game (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output where
  σ := Dealt.State T
  Z := Dealt.Ora T
  V := Dealt.Ora.Ans
  ν := Dealt.Ora.law
  first _ := do
    let rho ← sample (unif Key); let A ← sample (unif Mat); let ks ← sample (unif (Party G → Key))
    pure ((rho, A, fun i => (G.W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩)
  host x s := lower (Dealt.answer C' x s)
  last o s := lower <| if s.lost then pure false else s.group.elim (pure false) fun g =>
    verdict T c (fun y => call (Dealt.Ora.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
end Rime.BoundSessions.Agreement
