import Ml87.Glaze.Common.Tools.SpectrumShape
import Ml87.Glaze.Pingo.Scores.Proof.Fixed.CentreRing
-- A copy of `Pingo.Rate.Proof.Waves`, cut to what is used here.
/-! # The transform at 128 roots: Parseval's identity and its inverse -/
noncomputable section
namespace Pingo.Rate
open Finset hiding val
open Real Common.Negacyclic Squares Relation Glaze.Proof
open Common.Spectrum hiding wave
open Glaze (avg sd)

theorem fold {g : Fin 256 → ℝ} (h : ∀ j, g j.rev = g j) : ∑ j, g j = 2 * ∑ k : Fin 128, g (k.castLE (by omega)) := by
  rw [two_mul, Fin.sum_univ_add (a := 128) (b := 128) g, ← Equiv.sum_comp Fin.revPerm fun k : Fin 128 => g (k.natAdd 128)]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun k _ => ?_)
  rw [← h]
  exact congrArg g (Fin.ext (by have := k.2; simp [Fin.val_rev]; omega))

theorem stat_fold {g : Fin 256 → ℝ} (h : ∀ j, g j.rev = g j) (τ A : ℝ) :
    τ * avg g + A * sd g = stat τ A fun k => g (k.castLE (by omega)) := by
  have e : avg g = (∑ k : Fin 128, g (k.castLE (by omega))) / 128 := by rw [avg, fold h]; ring
  have e' : avg (fun j => (g j - avg g) ^ 2) = (∑ k : Fin 128, (g (k.castLE (by omega)) - avg g) ^ 2) / 128 := by
    rw [avg, fold (g := fun j => (g j - avg g) ^ 2) fun j => by rw [h]]; ring
  rw [sd, e', e, stat]

theorem val_add (a b : Fin 128 → ℝ) (k : ℕ) : val (fun t => a t + b t) k = val a k + val b k := by
  simp only [val, add_mul, sum_add_distrib]

theorem val_sq (a : Fin 128 → ℝ) : ∑ k : Fin 128, val a k ^ 2 = 128 * ∑ t, (if t = 0 then 1 else 2) * a t ^ 2 := by
  have h := avg_value_sq (whole a)
  have self : Glaze.SelfAdjoint (whole a) := fun m hm => by
    have := congrFun (conj_whole a) m
    rw [conj, if_neg hm] at this
    rw [← this, neg_neg]
  simp only [norm_sq_value self, value_whole] at h
  rw [avg, fold fun j => by rw [val_rev]] at h
  simp only [sq] at h ⊢
  rw [dot_whole _ (conj_whole _)] at h
  have e : ∀ t : Fin 128, whole a (t.castLE (by omega)) = a t := fun t => dif_pos t.2
  simp only [e, Fin.val_castLE] at h
  rw [show ∑ t, (if t = 0 then 1 else 2) * (a t * a t) = ∑ t, a t * ((if t = 0 then 1 else 2) * a t) from
    sum_congr rfl fun t _ => by ring, ← h]
  ring

theorem val_dot (a b : Fin 128 → ℝ) : ∑ k : Fin 128, val a k * val b k = 128 * ∑ t, (if t = 0 then 1 else 2) * (a t * b t) := by
  have h := val_sq fun t => a t + b t
  simp only [val_add, add_sq, mul_add, sum_add_distrib, val_sq, mul_assoc, ← mul_sum, mul_left_comm _ (2 : ℝ)] at h
  linarith

/-- The coefficients `Σ_k g_k cos(π (2 k + 1) t/256)/128` give the values `g` back. -/
theorem val_back (g : Fin 128 → ℝ) (j : Fin 128) : val (fun t => (∑ k, g k * wave k t) / 128) j = g j := by
  let W : Matrix (Fin 128) (Fin 128) ℝ := fun k t => (if t = 0 then 1 else 2) * wave k t
  let U : Matrix (Fin 128) (Fin 128) ℝ := fun t k => wave k t / 128
  have one (t : Fin 128) (k : ℕ) : val (Pi.single t 1) k = (if t = 0 then 1 else 2) * wave k t := by
    rw [val, sum_eq_single t (fun u _ hu => by rw [Pi.single_eq_of_ne hu, zero_mul]) (by simp), Pi.single_eq_same, one_mul]
  have h : U * W = 1 := by
    ext t u
    have h := val_dot (Pi.single t 1) (Pi.single u 1)
    rw [Fintype.sum_eq_single (α := Fin 128) t (f := fun i => (if i = 0 then 1 else 2 : ℝ) * (Pi.single (M := fun _ => ℝ) t 1 i *
      Pi.single (M := fun _ => ℝ) u 1 i)) (fun i hi => by rw [Pi.single_eq_of_ne hi, zero_mul, mul_zero]), Pi.single_eq_same, one_mul] at h
    simp only [one, mul_assoc, ← mul_sum] at h
    have m : (if t = 0 then 1 else 2 : ℝ) ≠ 0 := by split_ifs <;> norm_num
    rw [mul_left_comm, mul_right_inj' m] at h
    show ∑ k : Fin 128, wave k t / 128 * ((if u = 0 then 1 else 2) * wave k u) = _
    simp only [div_mul_eq_mul_div, ← sum_div, h, Matrix.one_apply, Pi.single_apply]
    ring
  have h' := congrFun (congrArg (fun M : Matrix _ _ ℝ => M.mulVec g) (mul_eq_one_comm.1 h)) j
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h'
  rw [← h', val]
  show _ = ∑ t : Fin 128, ((if t = 0 then 1 else 2) * wave j t) * ∑ k : Fin 128, wave k t / 128 * g k
  refine sum_congr rfl fun t _ => ?_
  rw [mul_comm, sum_div]
  congr 1
  exact sum_congr rfl fun k _ => by ring
end Pingo.Rate
