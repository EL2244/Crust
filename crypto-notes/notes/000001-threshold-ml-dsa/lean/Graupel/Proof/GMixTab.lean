import Graupel.Proof.GMixPlan
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Function Mldsa.LawG Mldsa.LawG.VG
open Graupel (Site)
open Graupel.Proof.Run (Place)
open Graupel.Rejection.Abstract (rho)
open Graupel.Proof.Gate (Hidden source)
set_option synthInstance.maxSize 2048

def tab (rows : List (ℕ × ℕ)) (v : ℤ) : ℤ := if v.natAbs ≤ 16 then 0 else v.sign * runValue rows (v.natAbs - 16)
theorem centred (φ : ZP) : φ.valMinAbs = (shifted φ).val - 384 := by
  have h : φ.val < 769 := ZMod.val_lt φ
  have e : (shifted φ).val = (φ.val + 384) % 769 := ZMod.val_add φ 384
  rw [ZMod.valMinAbs_def_pos, e]
  simp only [P]
  split <;> omega
theorem table_eq (rows : List (ℕ × ℕ)) (φ : ZP) : stepMap rows φ = tab rows ((shifted φ).val - 384) := by
  rw [← centred]; rfl
theorem getD_eq {rows : List (ℕ × ℕ)} (h : Tab.layout 33 rows = (List.range 769).map fun k : ℕ => tab rows (k - 384))
    (k : Fin 769) : (Tab.layout 33 rows).getD k 0 = tab rows (k.val - 384) := by
  rw [h]; simp [List.getD_eq_getElem?_getD]
theorem listA : Tab.layout 33 VU.rowsA = (List.range 769).map fun k : ℕ => tab VU.rowsA (k - 384) := by decide +kernel
theorem listB : Tab.layout 33 VU.rowsB = (List.range 769).map fun k : ℕ => tab VU.rowsB (k - 384) := by decide +kernel
theorem tA_shifted (φ : ZP) : VU.tA (shifted φ) = step0 φ := (getD_eq listA _).trans (table_eq _ φ).symm
theorem tB_shifted (φ : ZP) : VU.tB (shifted φ) = step1 φ := (getD_eq listB _).trans (table_eq _ φ).symm
end Graupel.Proof.Plan
