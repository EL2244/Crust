import Graupel.Proof.BindBasis
import Graupel.Proof.BindWitSizes
import Graupel.Proof.RealText
import Graupel.Proof.UpElseRow
import Graupel.Statement.Reductions.Commitments
open Common Common.Negacyclic
noncomputable section
namespace Graupel.Proof.Actual
open Classical Finset Function
open Graupel.Proof.Games
open Graupel.Proof.Up (modulus)
open Graupel (RQ)

theorem coef_red (v : Coefficients) : coefficients (ringElement v) = fun k => (v k : ZQ) := by
  rw [coefficients, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, element_eq]
  simp only [map_intCast]
  exact (ofCoefficients_cast v).symm
theorem coef_val (x : RQ) (k) : (coefficients x k).val = (Bind.coefs x k).val := by
  obtain ⟨v, rfl⟩ := ringElement_surjective x
  rw [coef_red, Bind.coefs_red, ← ZMod.ringEquivCongr_val same_modulus, map_intCast]
theorem coef_one : coefficients 1 0 = 1 := by
  rw [show (1 : RQ) = ringElement Bind.ones by rw [ringElement, Bind.elt_ones, map_one], coef_red]; rfl

def atX : Rg ℤ →+* RingOk := AdjoinRoot.lift (Int.castRingHom _) RingOk.X (by simp [RingOk.X_half])
theorem atX_ev (f : Fin 256 → ℤ) : atX (ev f) = ∑ k, f k • RingOk.X ^ k.val := by
  simp [ev, atX, ρ]
theorem elt_rows (v : Vec 60 ℤ) : RingOk.element v =
    ∑ j, atX (ev (elt v j)) * (RingOk.zeta7 ^ 3 ^ (j.val / 10) * RingOk.zeta11 ^ 2 ^ (j.val % 10)) := by
  refine (Up.sum_rows (n := 60) _).trans (sum_congr rfl fun j _ => ?_)
  rw [atX_ev, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have := j.isLt; have := k.isLt
  rw [smul_mul_assoc, ← mul_assoc, RingOk.basis, finProdFinEquiv_apply_val, show (k.val + 256 * j.val) % 256 = k by omega,
    show (k.val + 256 * j.val) / 2560 = j / 10 by omega, show (k.val + 256 * j.val) / 256 = j by omega]
  rfl
theorem turn_red (c : Challenge) (v : Vec 60 ℤ) : challengeElement c * ringElement v = ringElement (scale c v) := by
  rw [challengeElement, ringElement, ringElement, ← map_mul, elt_rows, elt_rows, mul_sum, ← atX_ev]
  simp only [ev_scale, map_mul atX, Int.cast_id, mul_assoc]
theorem turns (c : Challenge) (x : RQ) : coefficients (challengeElement c * x) = scale c (coefficients x) := by
  obtain ⟨v, rfl⟩ := ringElement_surjective x
  rw [turn_red, coef_red, coef_red]
  funext i
  simp only [scale, ringMul, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_neg, Int.cast_id]

end Graupel.Proof.Actual
