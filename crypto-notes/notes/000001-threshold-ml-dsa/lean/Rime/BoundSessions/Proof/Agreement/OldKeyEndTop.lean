import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.BoundSessions.Statement.AgreementVerdict
import Rime.Proof.KeyGeneration.Box
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Agreement.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.BoundSessions.Agreement.Keygen.Ending
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G}
def close (c : Event) (o : Dealt.Output) (s : Dealt.State T) : Prog _ (Dealt.Ora.Ans (T := T)) Bool :=
  if s.lost then pure false else s.group.elim (pure false) fun g =>
    verdict T c (fun y => call (Dealt.Ora.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
end Rime.BoundSessions.Agreement.Keygen.Ending
