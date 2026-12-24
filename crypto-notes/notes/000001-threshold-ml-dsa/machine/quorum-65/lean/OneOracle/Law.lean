import OneOracle.Form
import SelfTarget.Final
/-! Three forms with one oracle. -/
namespace Threshold.Moulin.OneOracle
open Target (small inj seek Slot reps)

/-- The solvers: with maps that are computed from uniform tables, and with a uniform injection (a law only). -/
noncomputable def byTables := Target.reduce (small Target.known)
noncomputable def byTablesQ := Target.reduceQ (small Target.known)
noncomputable def byInjection :=
  Target.reduce ((inj Classical.ofNonempty (MM.univ _) (MM.univ (Slot (Fin reps)))).map fun ι => (ι, seek ι))
noncomputable def way : Bool → Form
  | false => std byTables (51 / 40) Target.loss
  | true => std byInjection Target.factor fun q => Target.lossU q (3 * q)
noncomputable def wayQ : FormQ := stdQ byTablesQ (51 / 40) Target.lossQ
end Threshold.Moulin.OneOracle
