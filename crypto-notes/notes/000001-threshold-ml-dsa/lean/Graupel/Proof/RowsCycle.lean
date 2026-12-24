import Common.Tools.Prog
import Graupel.Proof.BindSlot
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.RowsLimbs
import Quantum.Proof.BaseForm
import Quantum.Proof.BaseServe
open Common
noncomputable section
namespace Graupel.Proof.Rows
open Finset Function

theorem one_ne {Q : ℕ} (h : 1 < Q) : (1 : RingSk.Mod Q) ≠ 0 := fun e => by
  have := (cut_elt_iff Q 1 0).1 (by rw [← mul_one (RingSk.reduce Q (RingSk.element 1)), ← mul_one (RingSk.reduce Q (RingSk.element 0)), e, mul_zero, mul_zero]) 0 0
  exact absurd (Int.le_of_dvd one_pos (Int.modEq_iff_dvd.1 this.symm)) (by omega)
theorem cut_ne {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) : RingSk.reduce p n ≠ 0 := fun e =>
  one_ne hp.one_lt (by rw [← inverse_spec hp.ne_zero ((Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 h))), map_mul, e, zero_mul])
def _root_.Graupel.RowKind.keyed : RowKind → Bool | RowKind.square | RowKind.moved _ | RowKind.switch => true | _ => false
theorem poly_one (j : Fin 11) (k : Fin 256) : keyPolynomial 1 j k = 1 := by
  have (i : Fin (5 * 256 + 6 * 256)) : Fin.append (1 : Vec 5 ℤ) (1 : Vec 6 ℤ) i = 1 := by
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp
  exact this _
theorem poly_zero (j : Fin 11) : keyPolynomial 0 j = 0 := funext fun k => by
  have (i : Fin (5 * 256 + 6 * 256)) : Fin.append (0 : Vec 5 ℤ) (0 : Vec 6 ℤ) i = 0 := by
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp
  exact this _
variable {r : Row}
theorem switch_same {r : Row} (k : r.kind = .switch) (S u u' s γ) : r.payload (S, u) s γ = r.payload (S, u') s γ := by
  simp only [Row.payload, Row.limb, k]
theorem loaded : ringElement (padded (1 : Vec 5 ℤ)) * roundedQuotient q ≠ ringElement (padded (0 : Vec 5 ℤ)) * roundedQuotient q := fun h => by
  simp only [mul_comm (ringElement _), ← Int.cast_natCast (R := RQ) (roundedQuotient q), ← Bind.red_smul] at h
  have := (ZMod.intCast_eq_intCast_iff ..).1 ((ringElement_eq_iff ..).1 h 0)
  exact absurd this (by decide +kernel)
end Graupel.Proof.Rows
