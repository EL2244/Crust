import Sylvanite.Spec.Cost.Table
/-! The ideal meaning of the table operations. -/
namespace Sylvanite.Cost
open Final

structure Tabs where
  pub : Table := []
  saved : Table := []
  priv : Table := []

noncomputable def sem : ∀ q : TOp, Tabs → PMF (q.Ans × Tabs)
  | .tick _, t => PMF.pure ((), t)
  | .word, t => (PMF.uniformOfFintype Word).map (·, t)
  | .hash b, t => (ro (unif _) b t.pub).map fun o => (o.1, { t with pub := o.2 })
  | .priv b, t => (ro (unif _) b t.priv).map fun o => (o.1, { t with priv := o.2 })
  | .put b v, t => PMF.pure ((), { t with pub := ⟨b, v⟩ :: t.pub, saved := ⟨b, v⟩ :: t.saved })
  | .mark, t => PMF.pure ((), { t with saved := t.pub, priv := [] })
  | .undo, t => PMF.pure ((), { t with pub := t.saved })

end Sylvanite.Cost
