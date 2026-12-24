import Refine.Glaze.Statement.Parts.KeyCheck
import Refine.Glaze.Proof.Nonce.Mass
import Glaze.Proof.Spectrum
/-! # Means and deviations at the roots, from coefficients -/
noncomputable section
namespace Refine.Glaze.KeyCheck
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical Finset Matrix
open Fips204 (R)
open Mldsa (intProduct)
open _root_.Glaze _root_.Glaze.Proof
open Nonce (adjoint get_fin ofFn_get sq_range)

theorem real_product (a b : R) (s t : ℝ) : times (Nonce.real a s) *ᵥ Nonce.real b t = Nonce.real (intProduct a b) (s * t) := by
  funext k
  simp only [Nonce.real, intProduct, Fin.getElem_fin, Vector.getElem_ofFn, mulVec, dotProduct, times]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp only [div_eq_mul_inv, mul_inv] <;> ring
theorem sq_real (a : R) (s : ℝ) : ∑ k, Nonce.real a s k ^ 2 = (Glaze.sq a.toList : ℝ) / s ^ 2 := by
  rw [sq_range, ← Fin.sum_univ_eq_sum_range (fun e => a[e]! ^ 2)]
  push_cast
  rw [sum_div]
  exact sum_congr rfl fun k _ => by rw [Nonce.real, get_fin, div_pow]
theorem adjoint_neg (a : R) (k : Fin 256) (hk : k ≠ 0) : (adjoint a)[-k] = -a[k] := by
  rw [get_fin, adjoint, ofFn_get _ _ (-k).isLt, Fin.eta, if_neg (neg_ne_zero.2 hk), get_fin, neg_neg, get_fin]
theorem value_adjoint (a : R) (s : ℝ) (j : Fin 256) :
    value (Nonce.real (adjoint a) s) j = (starRingEnd ℂ) (value (Nonce.real a s) j) := by
  unfold value
  rw [map_sum, ← Equiv.sum_comp (Equiv.neg (Fin 256)) fun k => (Nonce.real (adjoint a) s k : ℂ) * _root_.Glaze.root j ^ (k : ℕ)]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal, Equiv.neg_apply]
  by_cases hk : k = 0
  · subst hk; simp [Nonce.real, adjoint]
  · have k0 : k.val ≠ 0 := fun e => hk (Fin.ext e)
    have h1 : (-k).val + k.val = 256 := by have := k.2; rw [Fin.val_neg, if_neg hk]; omega
    have h2 : _root_.Glaze.root j ^ (-k).val * _root_.Glaze.root j ^ k.val = -1 := by rw [← pow_add, h1, root_pow]
    have h3 := conj_root_pow j k
    have : Nonce.real (adjoint a) s (-k) = -Nonce.real a s k := by
      rw [Nonce.real, Nonce.real, adjoint_neg a k hk, Int.cast_neg, neg_div]
    rw [this]
    push_cast
    linear_combination (-(Nonce.real a s k : ℂ) * (starRingEnd ℂ) (_root_.Glaze.root j ^ k.val)) * h2 +
      ((Nonce.real a s k : ℂ) * _root_.Glaze.root j ^ (-k).val) * h3
theorem value_norm (a : R) (s : ℝ) (j : Fin 256) :
    value (Nonce.real (intProduct (adjoint a) a) (s * s)) j = (‖value (Nonce.real a s) j‖ ^ 2 : ℝ) := by
  rw [← real_product, value_times, value_adjoint, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
theorem sd_eq (f : Fin 256 → ℝ) : sd f = √(avg (fun j => f j ^ 2) - avg f ^ 2) := by
  unfold sd
  congr 1
  have e : ∀ j, (f j - avg f) ^ 2 = f j ^ 2 - 2 * avg f * f j + avg f ^ 2 := fun j => by ring
  simp only [e]
  have h : ∑ j, f j = 256 * avg f := by unfold avg; ring
  rw [show (avg fun j => f j ^ 2 - 2 * avg f * f j + avg f ^ 2) = (∑ j, (f j ^ 2 - 2 * avg f * f j + avg f ^ 2)) / 256 from rfl,
    show (avg fun j => f j ^ 2) = (∑ j, f j ^ 2) / 256 from rfl, sum_add_distrib, sum_sub_distrib, ← mul_sum, h]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring
/-- An element with real values has their mean square as its squared length. -/
theorem avg_sq {G : Elt} {f : Fin 256 → ℝ} (h : ∀ j, value G j = f j) : avg (fun j => f j ^ 2) = ∑ k, G k ^ 2 := by
  rw [← avg_value_sq]
  simp only [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem adjoint_of (h : List ℤ) (s : ℝ) : SelfAdjoint (Nonce.real (selfAdjoint h) s) := by
  intro m hm
  have m0 : m.val ≠ 0 := fun e => hm (Fin.ext e)
  have h1 : (-m).val = 256 - m.val := by rw [Fin.val_neg, if_neg hm]
  have := m.2
  simp only [Nonce.real, selfAdjoint, Fin.getElem_fin, Vector.getElem_ofFn, h1]
  rw [← neg_div, ← Int.cast_neg]
  congr 2
  split_ifs <;> first | omega | rfl | simp [show 256 - (256 - m.val) = m.val by omega]
theorem kappa_mean {κ : R} {s : ℝ} (h : SelfAdjoint (Nonce.real κ s)) :
    avg (fun j => (value (Nonce.real κ s) j).re ^ 2) = (Glaze.sq κ.toList : ℝ) / s ^ 2 := by
  simp only [← norm_sq_value h]
  rw [avg_value_sq, sq_real]
theorem kappa_sd {κ : R} {s : ℝ} (h : SelfAdjoint (Nonce.real κ s)) (hs : 0 < s) :
    sd (fun j => (value (Nonce.real κ s) j).re ^ 2) =
      √((Glaze.sq (intProduct κ κ).toList - Glaze.sq κ.toList ^ 2 : ℤ) : ℝ) / s ^ 2 := by
  rw [sd_eq, kappa_mean h]
  have := sq_times (Nonce.real κ s) (Nonce.real κ s)
  rw [real_product, sq_real] at this
  simp only [← norm_sq_value h, _root_.sq (‖_‖ ^ 2)]
  rw [← this, ← Real.sqrt_sq (show 0 ≤ s ^ 2 by positivity), ← Real.sqrt_div' _ (by positivity)]
  congr 1
  rw [Real.sqrt_sq (by positivity)]
  push_cast
  field_simp

theorem pads : Pads := by
  intro ρ x D h S ω ⟨t0, _, s0, _⟩ hS
  have ha := adjoint_of h S
  refine ⟨ha, ?_⟩
  show _ ↔ ρ.tau * avg (fun j => (value (Nonce.real _ S) j).re ^ 2) + _ * sd (fun j => (value (Nonce.real _ S) j).re ^ 2) ≤ (ρ.b / S) ^ 2
  rw [kappa_mean ha, kappa_sd ha hS, K3]
  generalize Glaze.sq (selfAdjoint h).toList = M
  generalize Glaze.sq (intProduct (selfAdjoint h) (selfAdjoint h)).toList - M ^ 2 = V
  have s0' : (0 : ℝ) < ρ.spread := by exact_mod_cast s0
  have e : (ρ.tau * (M / S ^ 2) + ρ.spread / 100 * (√(V : ℝ) / S ^ 2) ≤ (ρ.b / S) ^ 2) ↔
      ρ.spread * √(V : ℝ) ≤ 100 * (ρ.b ^ 2 - ρ.tau * M : ℤ) := by
    rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right (by positivity)]
    push_cast
    constructor <;> intro <;> linarith
  rw [e]
  generalize ρ.b ^ 2 - ρ.tau * M = r
  have r0 := Real.sqrt_nonneg (V : ℝ)
  constructor
  · rintro ⟨a, b⟩
    have a : (0 : ℝ) ≤ r := by exact_mod_cast a
    have b : (ρ.spread : ℝ) ^ 2 * V ≤ (100 * r) ^ 2 := by exact_mod_cast b
    rw [← Real.sqrt_sq s0'.le, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_iff.2 ⟨by positivity, b⟩
  · intro a
    have r1 : (0 : ℝ) ≤ r := by nlinarith
    refine ⟨by exact_mod_cast r1, ?_⟩
    have : (ρ.spread : ℝ) ^ 2 * V ≤ (100 * r) ^ 2 := by
      have : (V : ℝ) ≤ √(V : ℝ) ^ 2 := by rw [Real.sq_sqrt']; exact le_max_left _ _
      have h2 := pow_le_pow_left₀ (by positivity) a 2
      rw [mul_pow] at h2
      nlinarith [sq_nonneg (ρ.spread : ℝ)]
    exact_mod_cast this

end Refine.Glaze.KeyCheck
