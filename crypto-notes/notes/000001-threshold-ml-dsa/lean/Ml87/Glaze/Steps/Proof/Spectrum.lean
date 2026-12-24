import Glaze.Statement.KeyCheck
import Ml87.Glaze.Common.Tools.NormSpectral
-- A copy of `Glaze.Proof.Spectrum`, cut to what is used here, with no constant changed.
/-! # Values at the roots of `X^256 + 1`: products, Parseval's identity and the Cauchy-Schwarz step -/
noncomputable section
namespace Glaze.Proof
open Finset Real Glaze Common Matrix
open scoped ComplexConjugate

lemma root_eq (j : Fin 256) : root j = Spectral.zz j := by
  unfold root Spectral.zz Spectral.om
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma value_eq (x : Elt) (j : Fin 256) : value x j = Spectral.ev x (Spectral.zz j) := by
  unfold value Spectral.ev
  rw [root_eq]

lemma root_pow (j : Fin 256) : root j ^ 256 = -1 := by rw [root_eq]; exact Spectral.zz_pow j

lemma norm_root (j : Fin 256) : ‖root j‖ = 1 := by rw [root_eq]; exact Spectral.zz_norm j

/-- Parseval's identity. -/
lemma avg_value_sq (x : Elt) : avg (fun j => ‖value x j‖ ^ 2) = ∑ k, x k ^ 2 := by
  have h := Spectral.parseval x
  rw [Finset.sum_range (fun j => ‖Spectral.ev x (Spectral.zz j)‖ ^ 2)] at h
  unfold avg
  simp only [value_eq]
  rw [h]
  ring

lemma times_mulVec (a f : Elt) : times a *ᵥ f = Spectral.nmul a f := rfl

lemma value_times (a f : Elt) (j : Fin 256) : value (times a *ᵥ f) j = value a j * value f j := by
  rw [times_mulVec, value_eq, value_eq, value_eq, Spectral.ev_nmul _ _ (Spectral.zz_pow j)]

/-- The squared length of a product is the mean of the products of the squared values. -/
lemma sq_times (a f : Elt) : ∑ k, (times a *ᵥ f) k ^ 2 = avg fun j => ‖value a j‖ ^ 2 * ‖value f j‖ ^ 2 := by
  rw [← avg_value_sq]
  simp only [value_times, norm_mul, mul_pow]

lemma avg_mono {f g : Fin 256 → ℝ} (h : ∀ j, f j ≤ g j) : avg f ≤ avg g := by
  unfold avg
  gcongr with j
  exact h j

lemma avg_mul (c : ℝ) (f : Fin 256 → ℝ) : avg (fun j => c * f j) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

lemma avg_const (c : ℝ) : avg (fun _ => c) = c := by
  simp [avg]

lemma avg_nonneg {f : Fin 256 → ℝ} (h : ∀ j, 0 ≤ f j) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun j _ => h j) (by norm_num)

lemma conj_root_pow (j : Fin 256) (k : ℕ) : conj (root j ^ k) * root j ^ k = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, norm_root]
  simp

/-- A self-adjoint element has real values. -/
lemma conj_value {a : Elt} (h : SelfAdjoint a) (j : Fin 256) : conj (value a j) = value a j := by
  unfold value
  rw [map_sum, ← Equiv.sum_comp (Equiv.neg (Fin 256)) fun k => (a k : ℂ) * root j ^ (k : ℕ)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal, Equiv.neg_apply]
  by_cases hk : k = 0
  · subst hk; simp
  · have h1 : (-k).val + k.val = 256 := by
      have := k.2
      have : k.val ≠ 0 := fun e => hk (Fin.ext e)
      rw [Fin.val_neg, if_neg hk]; omega
    have h2 : root j ^ (-k).val * root j ^ k.val = -1 := by rw [← pow_add, h1, root_pow]
    have h3 := conj_root_pow j k
    rw [h k hk]
    push_cast
    linear_combination ((a k : ℂ) * conj (root j ^ k.val)) * h2 - ((a k : ℂ) * root j ^ (-k).val) * h3

lemma norm_sq_value {a : Elt} (h : SelfAdjoint a) (j : Fin 256) : ‖value a j‖ ^ 2 = (value a j).re ^ 2 := by
  have him : (value a j).im = 0 := Complex.conj_eq_iff_im.1 (conj_value h j)
  rw [Complex.sq_norm, Complex.normSq_apply, him]
  ring

/-- The matrix of a self-adjoint element is symmetric. -/
lemma times_transpose {a : Elt} (h : SelfAdjoint a) : (times a)ᵀ = times a := by
  ext k e
  simp only [transpose_apply, times]
  rcases lt_trichotomy k e with hlt | rfl | hgt
  · rw [if_pos hlt.le, if_neg (not_le.2 hlt), ← neg_sub k e, h _ (sub_ne_zero.2 hlt.ne)]
  · rfl
  · rw [if_neg (not_le.2 hgt), if_pos hgt.le, ← neg_sub k e, h _ (sub_ne_zero.2 hgt.ne'), neg_neg]

/-- The Cauchy-Schwarz step: against an admissible challenge, a weight on the roots is worth at most `τ` times its mean
plus `A` times its deviation. -/
lemma avg_admissible {τ A : ℝ} {c : Elt} (hc : Admissible τ A c) (g : Fin 256 → ℝ) :
    avg (fun j => g j * ‖value c j‖ ^ 2) ≤ τ * avg g + A * sd g := by
  have hp : ∑ j, ‖value c j‖ ^ 2 = 256 * τ := by
    have := avg_value_sq c
    rw [hc.1] at this
    unfold avg at this
    linarith
  have hsplit : avg (fun j => g j * ‖value c j‖ ^ 2) =
      τ * avg g + (∑ j, (g j - avg g) * (‖value c j‖ ^ 2 - τ)) / 256 := by
    have e : ∀ j, (g j - avg g) * (‖value c j‖ ^ 2 - τ) =
        g j * ‖value c j‖ ^ 2 - τ * g j - avg g * ‖value c j‖ ^ 2 + avg g * τ := fun j => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold avg
    push_cast
    ring
  have hcs : (∑ j, (g j - avg g) * (‖value c j‖ ^ 2 - τ)) / 256 ≤
      sd g * √(avg fun j => (‖value c j‖ ^ 2 - τ) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => g j - avg g) (fun j => ‖value c j‖ ^ 2 - τ)
    rw [sd, ← Real.sqrt_mul (avg_nonneg fun j => sq_nonneg _)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow]
    refine (div_le_div_of_nonneg_right h (by norm_num)).trans (le_of_eq ?_)
    rw [show (avg fun j => (g j - avg g) ^ 2) = (∑ j, (g j - avg g) ^ 2) / 256 from rfl,
      show (avg fun j => (‖value c j‖ ^ 2 - τ) ^ 2) = (∑ j, (‖value c j‖ ^ 2 - τ) ^ 2) / 256 from rfl]
    generalize ∑ j, (g j - avg g) ^ 2 = a
    generalize ∑ j, (‖value c j‖ ^ 2 - τ) ^ 2 = b
    ring
  have hsd : 0 ≤ sd g := Real.sqrt_nonneg _
  have := mul_le_mul_of_nonneg_left hc.2 hsd
  rw [hsplit]
  linarith

end Glaze.Proof
