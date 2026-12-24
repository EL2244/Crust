import Rime.Estimates.Repair.Proof.KeyGeneration.PrfSpec
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellEufShape
import Rime.Estimates.Repair.Proof.KeyGeneration.Terms
/-! # Suites 7 and 11: the solvers of key generation on the route tested

This module names the layers of the route tested (Statement.Terms) and states the claims on them: the bound, its
growth in the chance after key generation, and the shapes of the layers. -/
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen
/-- The layers of key generation on the route tested, with the price toll of the steps that plant ρ. -/
def solvers : Solvers := ⟨Shell.toEuf, toKem, toPrf, bottom, toll⟩
def Claims : Prop := Bound solvers ∧ Grows solvers ∧ Profiled ∧ Shell.EufShape ∧ KemShape ∧ PrfShape
end Rime.Estimates.Repair.Still.Keygen
