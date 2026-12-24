import Common.Hops.Proof.Eval
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Counted.Proof.Library.Field.Base
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option maxRecDepth 4000
namespace Rime.Counted.Library.Leaves.Met
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Counted.Library.Named
open Common (Game)
open Common.Hop (Seen logger raise)
variable {Q Q' α β σ : Type} {R : Q → Type}

theorem leaves_after {T : β → Prop} {f : α → Prog Q R β} (h : ∀ a, Leaves T (f a)) : ∀ p : Prog Q R α, Leaves T (p.bind f)
  | .ret a => h a
  | .draw _ k => fun b => leaves_after h (k b)
  | .ask _ k => fun r => leaves_after h (k r)

end Rime.Counted.Library.Leaves.Met
