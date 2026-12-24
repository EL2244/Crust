import Mathlib.Data.List.Nodup
import Aggregate.Circuit.Statement.Fidelity.Exact

/-! # What the test `exact` shows

The test reads table 0 of a list, as an array of rows. No theorem takes it as a premise, and a list that passes may still
have no witness. The script `run/aggregate-lists.sh` runs it on the lists of the build. -/

namespace Aggregate.Iop.Fidelity.Tie

/-- **Exact lists.** If the test passes, rows take distinct places, each other row of each matrix of table 0 is zero at
every column, and distinct declared variables have distinct addresses. -/
def Exact : Prop := ∀ (C : Type) [Add C] [Mul C] [DecidableEq C] (val : Limbs → C) (L : Terms) ly P (s : Sh C),
  exact val L ly P s = true → let T := table val L (ly.mi + 5); let z := val (0, 0, 0, 0)
  (filled P s).Nodup ∧ (∀ i ∉ filled P s, ∀ t ∈ T.getD i [], sumAt z (T.getD i []) t.1 = z) ∧
    ((declared ly s).map (addrOf ly P)).Nodup

end Aggregate.Iop.Fidelity.Tie
