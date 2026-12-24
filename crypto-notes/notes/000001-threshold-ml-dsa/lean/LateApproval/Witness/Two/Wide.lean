import LateApproval.Witness.Signs
import MoulinTables.Witness.Two.Wide

/-! # The rate behind the gate in two rounds, on each row that takes late approval -/
noncomputable section
namespace LateApproval.Two.Witness
open Common Common.KeyOnly Finset
open MoulinCores (bits)
open MoulinTables (KeyTest keyShare challengeShare)
open MoulinTables.Two hiding passes
open MoulinTables.Two.Witness (listed)

/-- **The rate behind the gate under the wider caps** is that of the run with no gate. -/
theorem rateWide {p : Profile} (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (msg msg' : Public → Bytes) (runs : ∀ key, KeyTest key.2 → Runs C Q v key)
    (one : v.stock = 1) (wide : p.Wide v.digits) (shared : (v.points 0).Shared C) :
    let r := 0.99 * Real.exp (-p.row.level - widest p.row p.seeds p.digit) - 0.106
    0.22 ≤ r ∧ r * keyShare * challengeShare - bits 20 ≤ Pr (passes C C' Q v msg msg') :=
  passes_eq C C' Q v msg msg' ▸ MoulinTables.Main.rateTwoWide p C C' Q v msg msg' runs one wide shared
/-- **Each row meets its premises,** and one attempt passes with a chance of at least 0.019. -/
theorem listed_rate : ∀ x ∈ listed, ∀ C C' S S' : Finset x.1.Party, C ⊆ C' → #C' ≤ x.1.f → #S = x.1.T → #S' = x.1.T →
    ∃ v : Choices x.1, v.signers = S ∧ v.signers' = S' ∧ v.digits = x.2 ∧ (∀ key, KeyTest key.2 → Runs C 1 v key) ∧ v.stock = 1 ∧ x.1.Wide v.digits ∧
      (v.points 0).Shared C ∧ ∀ msg msg', 0.019 ≤ Pr (passes C C' 1 v msg msg') := by
  intro x hx C C' S S' hC hf hS hS'
  obtain ⟨v, a, b, c, -, d, e, f, g, h⟩ := MoulinTables.Two.Witness.listed_rate x hx C C' S S' hC hf hS hS'
  exact ⟨v, a, b, c, d, e, f, g, fun msg msg' => passes_eq C C' 1 v msg msg' ▸ h msg msg'⟩

end LateApproval.Two.Witness
