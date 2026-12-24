import Graupel.Proof.IdealKeygen.Waits
import Graupel.Turns.Keys.Proof.Tokens.Plan
open Graupel.Proof
/-! # After key generation, Graupel with tokens: what a draw keeps of the keys -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Common Graupel.Proof.Two
open Graupel.IdealKeygen (halves blank below)
/-- A draw changes the halves c0 of the table, and keeps the opening key and the public key. -/
theorem low_facts {o : Origin} {c : o.Choice} {κ κ' : Up.Keys engine} (h : κ' ∈ (low o c κ).support) :
    below (halves κ') (blank κ.table) = κ'.table ∧ κ'.x' = κ.x' ∧ κ'.k.pk = κ.k.pk ∧ κ'.k.T = κ.k.T := by
  cases o
  swap; · exact IdealKeygen.low_facts h
  obtain ⟨k, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  cases (PMF.mem_support_pure_iff ..).1 m
  exact ⟨rfl, rfl, rfl, rfl⟩
end Graupel.Turns.Keys.WithTokens
