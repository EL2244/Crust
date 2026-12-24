import Sylvanite.Spec.Reductions
import Sylvanite.Spec.GamesObserve
/-! `DummyFails`: a bound on the failure rate of a Blind attempt with a dummy in every slot. -/
open ENNReal
namespace Sylvanite.Suite
variable (S : Suite)

/-- For every ck and tag, and every h whose entries have squared norm at most Fh2, the attempt with a dummy in every
slot fails with probability at most f on every log of at most T entries. -/
def DummyFails (T : ℕ) (f : ℝ≥0∞) : Prop :=
  ∀ ck tag h, (∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) → ∀ L : S.cl.L, L.length ≤ T →
    Pr ((S.dummyAttempt ck tag h).run S.cl.ro L) (fun o => o.1 = none) ≤ f

end Sylvanite.Suite
