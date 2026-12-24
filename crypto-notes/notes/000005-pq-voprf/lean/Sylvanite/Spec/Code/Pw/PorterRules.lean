import Sylvanite.Spec.Code.Pw.WebProbe
import Sylvanite.Spec.Code.Pw.JoinedMore
import Sylvanite.Spec.Code.Pw.LiveKit
import Sylvanite.Spec.Passwords.PorterRules
/-! The games of Spec/Passwords/PorterRules with code/pw/src/porter.rs as the web server. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.RulesPlay
open Sylvanite.Pw Sylvanite.Pw.Rules HardenPlay ProbePlay
open Web (Desk)
open Probe (Event Out)
open WebPlay (okDesk)

section
variable {η K St SK : Type} (I : host.Host η K St SK)
  (run : Harden.Cfg → Desk → Event → Box K St → Run η (Out × Box K St))
open Classical in
/-- `Rules.game` with the steps of `run`. -/
noncomputable def game : CodeGame η Op Op.Ans Unit where
  σ := Notes × Box K St
  init := (fun r => ({}, { decoy := (r.toOption.map bV).getD [] })) <$> Run.call (I.rand · 32#usize)
  step
    | .step c d e, (n, s) => .pure <| (fun o => (o.1,
        { n.add s.view e with broken := n.broken || !decide (Rules.Keeps n s.view e o.1 o.2.view) }, o.2)) <$> run c d e s
    | .plant a y, (n, s) => .pure <| pure ((), n, { s with records := Function.update s.records a (some (buf y)) })
  tick _ s := s
  judge _ s := s.1.broken
  small
    | .step c d e => okCfg c ∧ okDesk d ∧ okEvent e
    | .plant _ y => y.length < 2 ^ 20
  refuse
    | .step .. => none
    | .plant .. => ()

/-- `Rules.current` with the steps of `run`. -/
noncomputable def current : CodeGame η Op Op.Ans Unit :=
  (game I run).watch false (fun q _ s s' x => x || behind q s.2.view s'.2.view) id
end

open Final Final.Model Code
/-- The steps are those of porter.rs. -/
noncomputable def onCurrent (X : Setting) (O : Final.Bytes → Block) :=
  current (X.host O) (@serve (X.hs O).toHasher _ _ _ _ (X.host O) ((X.coins O).ans X.hard))

end Sylvanite.Impl.Pw.RulesPlay
