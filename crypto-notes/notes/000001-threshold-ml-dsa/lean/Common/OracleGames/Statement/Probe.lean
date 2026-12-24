import Common.OracleGames.Statement.Base
/-! # Two kinds of calls

An oracle's values are drawn as they are read. No player, test or host reads the table of drawn values, so the
distribution is that of tables drawn whole at the start (Drawn, for countable answers). -/
noncomputable section
namespace Common
open Classical Function
variable {X Z α : Type} {V : Z → Type}
/-- Both calls give the value at a point. Where a game records calls, it records looks and not asks, and a relay answers the
adversary's queries by asks. -/
inductive Probe (X : Type) | ask (x : X) | look (x : X)
def Probe.point : Probe X → X | .ask x | .look x => x
end Common
