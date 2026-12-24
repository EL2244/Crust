import Ml87.Glaze.Groups.Statement.Programmed
-- A copy of `Ml87.Glaze.Joined.Statement.CodeMet` for keys on small groups.
/-! # The joined form: the premises on the programs can be met -/
noncomputable section
namespace Glaze.Game.Joined

/-- **Witness.** Some starting values have 21 bits, and with them the programs of the code meet the tables in the setting of each list that passes CheckList. -/
def CodeMet : Prop := ∃ reciprocal root, Starts reciprocal root ∧ ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ more, let Γ := L.written more
  ∃ P, Γ.Tabled P .printed (2 ^ (-44.4 : ℝ)) (2⁻¹ ^ 94) ∧ sampling P .printed = coded Γ.line reciprocal root

end Glaze.Game.Joined
