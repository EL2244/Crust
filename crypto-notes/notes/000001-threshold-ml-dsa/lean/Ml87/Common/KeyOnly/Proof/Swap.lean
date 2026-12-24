import Ml87.Common.KeyOnly.Proof.Fixed
import Ml87.Common.KeyOnly.Statement
import Common.KeyOnly.Proof.Whole
import Ml87.Common.Ladder.Proof.Forgery
import Ml87.Common.Tools.Ratio
-- A copy of `Common.KeyOnly.Proof.Swap` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The chance of truth under a bind -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
open scoped ENNReal
theorem bind_true {β : Type} (p : PMF β) (f : β → PMF Prop) : p.bind f True = mean p fun b => f b True := rfl
variable (g : Bytes → Out)
end Common.KeyOnly
