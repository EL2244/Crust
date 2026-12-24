import Ml87.Common.Hardness
import Common.Hops.Gains
-- A copy of `Common.KeyOnly.Statement` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The hash with values written over it -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
open scoped ENNReal

/-! ## The table of written values -/
/-- The values written over the hash. -/
abbrev Table := Bytes → Option Out
/-- The hash as the adversary sees it. -/
def read (T : Table) (x : Bytes) : P Out := (T x).elim (call x) pure
end Common.KeyOnly
