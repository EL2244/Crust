import Graupel.Proof.GNormRemData
import Graupel.Proof.Rejection.Khin
open Graupel.Rejection.Abstract

open Finset Real
open scoped Nat

namespace Mldsa.LawG.At120.Hrem

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma df_eq (p : ℕ) : df p = (2 * p - 1)‼ := by
  induction p with
  | zero => rfl
  | succ p ih =>
    show df p * (2 * p + 1) = (2 * (p + 1) - 1)‼
    rw [ih]
    rcases p with _ | p
    · rfl
    · rw [show 2 * (p + 1 + 1) - 1 = (2 * (p + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two,
        show 2 * (p + 1) - 1 + 2 = 2 * (p + 1) + 1 by omega, mul_comm]

theorem beta_kh {U : Matrix ι ι ℝ} (hU : Flat U) (S : Finset ι) {p K : ℕ} (hp : 1 ≤ p)
    (hK : 2 * p ≤ K) :
    betaS U S K ≤ S.card * ((2 * p - 1)‼ : ℝ) * ((S.card : ℝ) / Fintype.card ι) ^ p :=
  (Khin.betaAnti U hU S (2 * p) K hK).trans (Khin.khintchine U hU S p hp)

lemma exp_neg_le (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ (64 / (64 + x)) ^ 64 := by
  have h1 : x / 64 + 1 ≤ Real.exp (x / 64) := Real.add_one_le_exp _
  have h2 : (x / 64 + 1) ^ 64 ≤ Real.exp (x / 64) ^ 64 := pow_le_pow_left₀ (by positivity) h1 _
  rw [← Real.exp_nat_mul, show ((64 : ℕ) : ℝ) * (x / 64) = x by push_cast; ring] at h2
  have h3 : (64 / (64 + x)) ^ 64 = 1 / (x / 64 + 1) ^ 64 := by
    have e : (64 : ℝ) / (64 + x) = 1 / (x / 64 + 1) := by field_simp; ring
    rw [e, one_div_pow]
  rw [h3, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h2

theorem beta_tr {U : Matrix ι ι ℝ} (hU : Flat U) (S : Finset ι) (hS : S.Nonempty) {L K : ℕ}
    (hL : 1 ≤ L) (hLK : L ≤ K) {v : ℝ} (hv1 : v ≤ 1)
    (hv : (1 + (64 * (Fintype.card ι : ℝ) / (64 * Fintype.card ι + 2 * L * S.card)) ^ 64) / 2 ≤ v) :
    betaS U S K ≤ 2 * S.card * v ^ (Fintype.card ι / S.card) := by
  have hr : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hH : (0 : ℝ) < Fintype.card ι := by
    obtain ⟨i, -⟩ := hS; exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 := Khin.betaAnti U hU S L K hLK
  have h2 := Khin.tropp U hU S hS L hL (L : ℝ) hL'
  set y : ℝ := L * S.card / Fintype.card ι with hy
  have hy0 : 0 ≤ y := by positivity
  set w : ℝ := (1 + Real.exp (-(2 * y))) / 2 with hw
  have hcosh : Real.cosh y = Real.exp y * w := by
    rw [Real.cosh_eq, hw]
    have : Real.exp (-y) = Real.exp y * Real.exp (-(2 * y)) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  have hw0 : 0 < w := by positivity
  have hpow : Real.cosh (L * S.card / Fintype.card ι) ^ ((Fintype.card ι : ℝ) / S.card) =
      Real.exp L * w ^ ((Fintype.card ι : ℝ) / S.card) := by
    rw [← hy, hcosh, Real.mul_rpow (Real.exp_pos _).le hw0.le, ← Real.exp_mul]
    congr 2
    rw [hy]; field_simp
  have hfirst : ((L : ℝ) / (Real.exp 1 * L)) ^ L = Real.exp (-(L : ℝ)) := by
    have e : (L : ℝ) / (Real.exp 1 * L) = Real.exp (-1) := by
      rw [Real.exp_neg]; field_simp
    rw [e, ← Real.exp_nat_mul]; ring_nf
  have h3 : betaS U S K ≤ 2 * S.card * w ^ ((Fintype.card ι : ℝ) / S.card) := by
    refine h1.trans (h2.trans (le_of_eq ?_))
    rw [hfirst, hpow, Real.exp_neg]
    field_simp
  have hwv : w ≤ v := by
    refine le_trans ?_ hv
    rw [hw]
    have := exp_neg_le (2 * y) (by positivity)
    have e : 64 / (64 + 2 * y) = 64 * (Fintype.card ι : ℝ) / (64 * Fintype.card ι + 2 * L * S.card) := by
      rw [hy]; field_simp
    rw [e] at this
    linarith
  have hv0 : 0 < v := hw0.trans_le hwv
  have h4 : w ^ ((Fintype.card ι : ℝ) / S.card) ≤ v ^ ((Fintype.card ι : ℝ) / S.card) :=
    Real.rpow_le_rpow hw0.le hwv (by positivity)
  have h5 : v ^ ((Fintype.card ι : ℝ) / S.card) ≤ v ^ (((Fintype.card ι / S.card : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hv0 hv1 (Nat.cast_div_le)
  rw [Real.rpow_natCast] at h5
  calc betaS U S K ≤ 2 * S.card * w ^ ((Fintype.card ι : ℝ) / S.card) := h3
    _ ≤ 2 * S.card * v ^ (Fintype.card ι / S.card) := by gcongr; exact h4.trans h5

end Mldsa.LawG.At120.Hrem
