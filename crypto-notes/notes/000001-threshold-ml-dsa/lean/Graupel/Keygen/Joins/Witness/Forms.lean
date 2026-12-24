import Graupel.Keygen.Joins.Witness.Rules
import Graupel.Keygen.Joins.Witness.OwnTop
import Graupel.Keygen.Joins.Witness.ContainsWhole
/-! # The witnesses and controls for the forms -/
namespace Graupel.Keygen.Joins.Control
theorem formsWon : FormsWon :=
  ⟨four, signingWon, crewsWon, tokensWon, flatWon, resharingWon, Links.Joins.Control.contains, Whole.Joins.Control.contains⟩
theorem formsControls : FormsControls := ⟨formRules, flatRules, resharingRules, noClash⟩
theorem reached : Links.Joins.Control.Reached := Links.Joins.Control.reached
theorem reachedAll : Links.Joins.Control.ReachedAll := Links.Joins.Control.reachedAll
end Graupel.Keygen.Joins.Control
