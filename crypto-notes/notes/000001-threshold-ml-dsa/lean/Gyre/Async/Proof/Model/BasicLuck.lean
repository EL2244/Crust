import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Statement.Model.Knowledge

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Basic

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

theorem noLuck_step {c : Ctx K A P} {F : Faults} {act : Act P A} {s s' : State P A} (h : c.step F act s = some s')
    (hn : c.NoLuck s') : c.NoLuck s :=
  ⟨fun _ _ _ hH => hn.1 _ _ _ (had_step h hH), fun _ hH => hn.2.1 _ (had_step h hH),
    fun _ _ _ _ hH => hn.2.2.1 _ _ _ _ (had_step h hH),
    fun _ _ _ _ _ _ _ hH => hn.2.2.2 _ _ _ _ _ _ _ (had_step h hH)⟩

end Basic

end Gyre.Async
