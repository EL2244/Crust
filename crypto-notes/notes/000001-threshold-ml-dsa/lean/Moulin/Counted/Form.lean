import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.LogicParts
import Cost.Statement.Circuit
import Quantum.Proof.BuiltOwn
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
noncomputable section
namespace Cost.Circuit
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val
open Cost.Circuit.Shape (known node bits)
open Cost.Data (code)

abbrev nought' : Shape := known (num 0)
abbrev marked' (u : Shape) : Shape := .table (num 0) u
end Cost.Circuit
