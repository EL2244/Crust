import Gyre.Reshare.Proof.Order
import Gyre.Engine.Proof.Other
import Gyre.Engine.Proof.Formed
/-! # Two facts on names that fit, for the twin answers in Other -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header Twin
  ite_rel ite_map_eq)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-! ## Names on the line -/
theorem Name.Fit.task {n : Name p} (h : n.Fit) : n.sid.1.Fit := by
  cases n with
  | born c r M V rho t => exact h
  | moved old c r M V => exact h.1
theorem Name.root_fit_born {n : Name p} (hr : n.root = n) (h : n.Fit) : ∃ c r M V rho t, n = .born c r M V rho t ∧ c.Fit := by
  obtain ⟨c, r, M, V, rho, t, e⟩ := Name.root_born n
  rw [hr] at e; subst e; exact ⟨_, _, _, _, _, _, rfl, h⟩
end Gyre.Reshare
