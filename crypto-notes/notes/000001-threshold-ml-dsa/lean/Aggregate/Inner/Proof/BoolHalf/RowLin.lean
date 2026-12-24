import Aggregate.Circuit.Proof.Chi.Check
import Aggregate.Inner.Statement.BoolHalf

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open scoped Classical

namespace Aggregate.Iop.Inner.BoolProof

variable {K E : Type} [Field K] [Field E] [Algebra K E] [CharP E 2] (B : Bool8 K E) (D : Drawn E)

theorem d_emb (hA : B.A ^ 8 + B.A ^ 4 + B.A ^ 3 + B.A + 1 = 0) (x : Fin 5) :
    B.d x = Chi.emb (algebraMap K E B.A) (Chi.DELTA x) := by
  set a := algebraMap K E B.A with ha
  have hA' : a ^ 8 + a ^ 4 + a ^ 3 + a + 1 = 0 := by
    rw [ha]; simpa using congrArg (algebraMap K E) hA
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have a0 : a ≠ 0 := fun h => by rw [h] at hA'; simp at hA'
  rw [Chi.emb_delta]
  simp only [Bool8.d, Bool8.g, ← ha]
  have p : ∀ i j : ℕ, a ^ i * a ^ j ≠ 0 := fun i j => mul_ne_zero (pow_ne_zero _ a0) (pow_ne_zero _ a0)
  fin_cases x
  · show a ^ 5 / (a ^ 0 * a ^ 2) = a ^ 3; rw [div_eq_iff (p _ _)]; ring
  · show a ^ 5 / (a ^ 1 * a ^ 3) = a; rw [div_eq_iff (p _ _)]; ring
  · show a ^ 5 / (a ^ 2 * a ^ 4) = 1 + a ^ 2 + a ^ 3 + a ^ 7
    rw [div_eq_iff (p _ _)]; linear_combination (-a ^ 5) * hA' + a ^ 5 * h2
  · show a ^ 5 / (a ^ 3 * a ^ 0) = a ^ 2; rw [div_eq_iff (p _ _)]; ring
  · show a ^ 5 / (a ^ 4 * a ^ 1) = 1; rw [div_eq_iff (p _ _)]; ring

theorem wb_lane (x y : Fin 5) :
    (x + 5 * y : ℕ) / 5 = y ∧ (x + 5 * y : ℕ) % 5 = x := by omega

theorem chi_row (hA : B.A ^ 8 + B.A ^ 4 + B.A ^ 3 + B.A + 1 = 0) (q1 q0 : E) (dd : Chi.PairBits)
    (b : Fin 2) (y : Fin 5) :
    q1 * eqv 5 D.zy y * (D.al 0 * Chi.rowP (algebraMap K E B.A) dd b (.inl y) 0 +
      D.al 1 * Chi.rowP (algebraMap K E B.A) dd b (.inl y) 1 +
      D.al 2 * Chi.rowP (algebraMap K E B.A) dd b (.inl y) 2 +
      D.al 3 * Chi.rowP (algebraMap K E B.A) dd b (.inl y) 3) +
    D.al 4 * q0 * B.zk y * Chi.rowP (algebraMap K E B.A) dd b (.inl y) 4 =
    ∑ x : Fin 5, (q1 * Bool8.wb1 B D (x + 5 * y) + D.al 4 * q0 * Bool8.wb0 B (x + 5 * y)) *
        Chi.bit (dd.B b y x) +
      D.al 4 * q0 * ∑ x : Fin 5, Bool8.wo B (x + 5 * y) * (Chi.bit (dd.O b y x) + Chi.bit (dd.rc b y x)) := by
  set a := algebraMap K E B.A with ha
  have hd : ∀ x : Fin 5, B.d x = Chi.emb a (Chi.DELTA x) := d_emb B hA
  have hx : ∀ x : Fin 5, (x + 5 * y : ℕ) / 5 = y ∧ (x + 5 * y : ℕ) % 5 = x := fun x => wb_lane x y
  simp only [Bool8.wb1, Bool8.wb0, Bool8.wo, (hx _).1, (hx _).2, Bool8.g, ← ha]
  simp only [Chi.rowP, Chi.PAIRS, Fin.sum_univ_five, Chi.emb_gamma, Chi.emb_linb, ← hd]
  simp only [Fin.isValue, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_eq_getElem?_getD]
  have d1 : B.d 1 = a := by
    have := hd 1
    rw [Chi.emb_delta] at this
    simpa using this
  norm_num [d1]
  ring

omit [CharP E 2] in
theorem gen_row (q1 q0 : E) (dd : Chi.PairBits) (b : Fin 2) (g : Fin 16) :
    q1 * eqv 5 D.zy (16 + g) * (D.al 0 * Chi.rowP (algebraMap K E B.A) dd b (.inr g) 0 +
      D.al 1 * Chi.rowP (algebraMap K E B.A) dd b (.inr g) 1 +
      D.al 2 * Chi.rowP (algebraMap K E B.A) dd b (.inr g) 2 +
      D.al 3 * Chi.rowP (algebraMap K E B.A) dd b (.inr g) 3) +
    D.al 4 * q0 * B.zk (16 + g) * Chi.rowP (algebraMap K E B.A) dd b (.inr g) 4 =
    q1 * eqv 5 D.zy (16 + g) * (D.al 0 * Chi.bit (dd.a1 b g) + D.al 1 * Chi.bit (dd.b1 b g) +
      B.g 1 * D.al 2 * Chi.bit (dd.a2 b g) + D.al 3 * Chi.bit (dd.b2 b g)) +
    D.al 4 * q0 * B.zk (16 + g) * (Chi.bit (dd.c1 b g) + B.g 1 * Chi.bit (dd.c2 b g)) := by
  simp only [Chi.rowP, Bool8.g, pow_one, Fin.isValue, Matrix.cons_val]
  rw [Chi.emb_alpha]; ring

end Aggregate.Iop.Inner.BoolProof
