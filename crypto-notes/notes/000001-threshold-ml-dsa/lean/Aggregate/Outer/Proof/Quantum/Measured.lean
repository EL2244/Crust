import Aggregate.Outer.Proof.Quantum.Defs
import Aggregate.Outer.Statement.Chains
open Compressed

open Classical Finset

namespace Aggregate.Iop.Oracle.Flow

open Aggregate.Iop.Chains

variable {C V W : Type} [Fintype C] [Fintype V] [Fintype W] {K : ℕ}

theorem toDB_eq_cell (R D : DB C V) (h : C → V) :
    toDB R D h = ((∏ c, cell V (angle R c) (D c) (h c) : ℝ) : ℂ) := by
  rw [toDB, Complex.ofReal_prod]
  refine prod_congr rfl fun c _ => ?_
  by_cases hc : R c = none <;> cases D c <;>
    simp [angle, hc, cell, entryS, apply_ite Complex.ofReal]

theorem measuredFrom_eq_meas [AddCommGroup V] (E : DB C V → DB C V → Prop) (r : ℝ)
    (P : Prog C V W K) : ∀ (Ψ : Reg C V W K → (C → V) → ℂ) (R : DB C V),
      measuredFrom E P (fun h z => r * Ψ z h) R =
        r ^ 2 * meas (fun R D => if E R D then 1 else 0) P Ψ R := by
  induction P with
  | stop =>
    intro Ψ R
    simp only [measuredFrom, meas, pot, rho, mass, comp, toDB_eq_cell, mul_sum _ _ (r ^ 2)]
    refine sum_congr rfl fun D _ => ?_
    split_ifs
    · rw [one_mul, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      simp only [mul_left_comm _ (r : ℂ), ← mul_sum, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    · simp
  | call c next ih =>
    intro Ψ R
    simp only [measuredFrom, meas, mul_sum, ← ih]
    refine sum_congr rfl fun v _ => ?_
    congr 1
    funext h z
    by_cases e : h c = v <;> simp [cut, e]
  | layer slots next ih => intro Ψ R; exact ih (shift slots Ψ) R
  | act m op next ih =>
    intro Ψ R
    simp only [measuredFrom, meas, mul_sum, ← ih]
    refine sum_congr rfl fun o _ => ?_
    congr 1
    funext h z
    simp [app, Matrix.mulVec, dotProduct, mul_sum, mul_left_comm]

theorem measured_eq_meas [AddCommGroup V] (P : Prog C V W K) (ψ : Reg C V W K → ℂ)
    (E : DB C V → DB C V → Prop) :
    measured P ψ E = meas (fun R D => if E R D then 1 else 0) P (fun z _ => ψ z) (fun _ => none) /
      Fintype.card (C → V) := by
  have h := measuredFrom_eq_meas E (√(Fintype.card (C → V)))⁻¹ P (fun z _ => ψ z) fun _ => none
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← div_eq_inv_mul] at h
  rw [← h, measured]
  congr 1
  funext _ z
  simp [div_eq_inv_mul]

end Aggregate.Iop.Oracle.Flow
