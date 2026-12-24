import Pingo.Squares.Statement.Shape
import Pingo.Relation.Proof.Batch
import Pingo.Relation.Proof.Affine
import Glaze.Proof.Spectrum

/-! # Self-adjoint elements at the roots, and what a passing part gives -/
noncomputable section
namespace Pingo.Squares
open Finset Coin Relation Real Common.Negacyclic
open Glaze (Elt avg sd)
open Glaze.Proof

/-- `cos(π (2 j + 1) t/256)`. -/
def wave (j t : ℕ) : ℝ := cos (π * ((2 * j + 1) * t : ℕ) / 256)
/-- The value at root `j` of the self-adjoint element with the given 128 coefficients. -/
def val (a : Fin 128 → ℝ) (j : ℕ) : ℝ := ∑ t, a t * ((if t = 0 then 1 else 2) * wave j t)
/-- An integer element as a real one. -/
abbrev lift (x : Fin 256 → ℤ) : Elt := fun k => x k

theorem value_re (a : Elt) (j : Fin 256) : (Glaze.value a j).re = ∑ k, a k * wave j k := by
  unfold Glaze.value
  rw [Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.re_ofReal_mul, Glaze.root, ← Complex.exp_nat_mul, wave, ← Complex.exp_ofReal_mul_I_re]
  congr 3; push_cast; ring

theorem conj_wave (j : ℕ) : conj (fun k : Fin 256 => wave j k) = fun k : Fin 256 => wave j k := funext fun k => by
  unfold conj
  split_ifs with h
  · rw [h]
  · have hv : (-k).val = 256 - k.val := by rw [Fin.val_neg, if_neg h]
    beta_reduce
    rw [hv, wave, wave, show π * ((2 * j + 1) * (256 - k.val) : ℕ) / 256 =
      π - π * ((2 * j + 1) * k.val : ℕ) / 256 + j * (2 * π) by push_cast [Nat.cast_sub k.2.le]; ring,
      cos_add_nat_mul_two_pi, cos_pi_sub, neg_neg]

theorem value_whole (a : Fin 128 → ℝ) (j : Fin 256) : (Glaze.value (whole a) j).re = val a j := by
  rw [value_re, dot_whole a (conj_wave j)]; rfl

theorem whole_of_conj {R : Type} [CommRing R] [IsAddTorsionFree R] {a : Fin 256 → R} (h : conj a = a) :
    whole (fun t : Fin 128 => a (t.castLE (by omega))) = a := funext fun m => by
  have hm := congrFun h m
  unfold whole
  split_ifs with h1 h2
  · rfl
  · have h0 : m ≠ 0 := by rintro rfl; simp at h2
    rw [conj, if_neg h0] at hm
    rw [← hm]
    exact congrArg (fun i => -a i) (Fin.ext (by rw [Fin.val_neg m, if_neg h0]; rfl))
  · obtain rfl : m = 128 := Fin.ext (by show m.val = 128; omega)
    rw [conj, if_neg (by decide), show -(128 : Fin 256) = 128 by decide] at hm
    exact (neg_eq_self.1 hm).symm

theorem fold_root (j : Fin 256) : ∃ k : Fin 128, ∀ a, val a j = val a k := by
  by_cases h : j.val < 128
  · exact ⟨⟨j, h⟩, fun _ => rfl⟩
  · refine ⟨⟨255 - j, by omega⟩, fun a => sum_congr rfl fun t _ => ?_⟩
    have := j.2
    rw [wave, wave, show π * ((2 * (255 - j.val) + 1) * t.val : ℕ) / 256 =
      -(π * ((2 * j.val + 1) * t.val : ℕ) / 256) + t.val * (2 * π) by push_cast [Nat.cast_sub (show j.val ≤ 255 by omega)]; ring,
      cos_add_nat_mul_two_pi, cos_neg]

theorem val_rev (a : Fin 128 → ℝ) (j : Fin 256) : val a j.rev = val a j := sum_congr rfl fun t _ => by
  have := j.2
  rw [wave, wave, Fin.val_rev, show 256 - (j.val + 1) = 255 - j.val by omega, show π * ((2 * (255 - j.val) + 1) * t.val : ℕ) / 256 =
    -(π * ((2 * j.val + 1) * t.val : ℕ) / 256) + t.val * (2 * π) by push_cast [Nat.cast_sub (show j.val ≤ 255 by omega)]; ring,
    cos_add_nat_mul_two_pi, cos_neg]

theorem value_conj (a : Elt) (j : Fin 256) : Glaze.value (conj a) j = starRingEnd ℂ (Glaze.value a j) := by
  unfold Glaze.value
  rw [map_sum, ← Equiv.sum_comp (Equiv.neg (Fin 256)) fun k => ((conj a k : ℝ) : ℂ) * Glaze.root j ^ (k : ℕ)]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal, Equiv.neg_apply]
  by_cases hk : k = 0
  · subst hk; simp [conj]
  · have h1 : (-k).val + k.val = 256 := by
      have := k.2
      have : k.val ≠ 0 := fun e => hk (Fin.ext e)
      rw [Fin.val_neg, if_neg hk]; omega
    have h2 : Glaze.root j ^ (-k).val * Glaze.root j ^ k.val = -1 := by rw [← pow_add, h1, root_pow]
    have h3 := conj_root_pow j k
    rw [conj, if_neg (neg_ne_zero.2 hk), neg_neg]
    push_cast
    linear_combination (-(a k : ℂ) * starRingEnd ℂ (Glaze.root j ^ k.val)) * h2 + ((a k : ℂ) * Glaze.root j ^ (-k).val) * h3

theorem value_mul (a b : Elt) (j : Fin 256) : Glaze.value (mul a b) j = Glaze.value a j * Glaze.value b j := value_times a b j

theorem value_gram (a : Elt) (j : Fin 256) : Glaze.value (mul a (conj a)) j = (‖Glaze.value a j‖ ^ 2 : ℝ) := by
  rw [value_mul, value_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem gram_zero {R : Type} [CommRing R] (a : Fin 256 → R) : mul a (conj a) 0 = ∑ k, a k ^ 2 := by
  rw [← dot_eq]; simp only [sq]

theorem gram_le (a : Elt) (t : Fin 256) : |mul a (conj a) t| ≤ mul a (conj a) 0 := by
  rw [gram_zero]
  refine abs_le_of_sq_le_sq ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans_eq ?_
  rw [sq (∑ k, a k ^ 2)]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.subLeft t) fun k => a k ^ 2]
    exact sum_congr rfl fun e _ => by split_ifs <;> simp
  · rw [← Equiv.sum_comp (Equiv.neg (Fin 256)) fun k => a k ^ 2]
    exact sum_congr rfl fun e _ => by unfold conj; split_ifs with h <;> simp [h]

/-- The variance of the squared values is a sum of squared coefficients. -/
theorem avg_gram (a : Elt) (m : ℝ) : avg (fun j => (‖Glaze.value a j‖ ^ 2 - m) ^ 2) =
    ∑ t, mul a (conj a) t ^ 2 - 2 * m * ∑ k, a k ^ 2 + m ^ 2 := by
  rw [← avg_value_sq, ← avg_value_sq]
  simp only [value_gram, Complex.norm_real, Real.norm_eq_abs, sq_abs, avg, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, ← mul_sum]
  push_cast; ring

theorem lift_spin (c x : Fin 256 → ℤ) : lift (spin c x) = mul (lift c) (lift x) := funext fun k => by
  simp only [lift, spin, mul]; push_cast; rfl

theorem lift_whole (κ : Fin 128 → ℤ) : lift (whole κ) = whole fun t => (κ t : ℝ) :=
  funext fun m => (map_whole (Int.castRingHom ℝ) κ m).symm

theorem spin_adjoint (c : Fin 256 → ℤ) : JointTest.polyMul c (JointTest.conjugate c) = spin c (adjoint c) :=
  funext fun k => by simp only [spin, Int.cast_id]; rfl

theorem lift_gram (c : Fin 256 → ℤ) : lift (spin c (adjoint c)) = mul (lift c) (conj (lift c)) := by
  rw [lift_spin]; exact congrArg _ (adjoint_eq c)

theorem admissible_of_fit {c : Fin 256 → ℤ} (h : JointTest.Fit c) : Glaze.Admissible 49 44.76 (lift c) := by
  have h1 : ∑ k, lift c k ^ 2 = 49 := by exact_mod_cast h.1
  refine ⟨h1, Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩⟩
  have h2 : (10 : ℝ) ^ 4 * (∑ t, lift (spin c (adjoint c)) t ^ 2 - 49 ^ 2) ≤ 4476 ^ 2 := by
    rw [← spin_adjoint]; exact_mod_cast h.2.1
  rw [avg_gram, h1, ← lift_gram]; linarith

theorem admits_proof : Admits := by
  intro c hc hs
  have e : spin c (adjoint c) = mul c (conj c) := funext fun k => by simp only [spin, Int.cast_id]; rfl
  have h1 := dot_whole (fun t : Fin 128 => mul c (conj c) (t.castLE (by omega))) (conj_mul_conj c)
  rw [whole_of_conj (conj_mul_conj c), ← add_sum_erase _ _ (mem_univ (0 : Fin 128)), ← filter_ne'] at h1
  have h2 : ∑ t : Fin 128 with t ≠ 0, mul c (conj c) (t.castLE (by omega)) * ((if t = 0 then 1 else 2) *
      mul c (conj c) (t.castLE (by omega))) = 2 * ∑ t : Fin 128 with t ≠ 0, mul c (conj c) (t.castLE (by omega)) ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun t ht => by rw [if_neg (mem_filter.1 ht).2]; ring
  rw [h2, if_pos rfl, show Fin.castLE (show 128 ≤ 256 by omega) 0 = 0 from rfl, gram_zero, hc] at h1
  simp only [← sq] at h1
  rw [JointTest.Fit, spin_adjoint, e, h1, and_iff_left hs]
  omega

/-- The squared values of `κ` at the integer scale. -/
def squares (κ : Fin 128 → ℤ) (j : Fin 256) : ℝ := val (fun t => κ t) j ^ 2

theorem squares_eq (κ : Fin 128 → ℤ) (j : Fin 256) : ‖Glaze.value (lift (whole κ)) j‖ ^ 2 = squares κ j := by
  rw [norm_sq_value, lift_whole, value_whole, squares]
  intro m hm
  have := congrFun (conj_whole κ) m
  rw [conj, if_neg hm] at this
  simp only [lift, ← this]; push_cast; ring

theorem avg_squares (κ : Fin 128 → ℤ) : avg (squares κ) = ∑ k, lift (whole κ) k ^ 2 := by
  rw [← avg_value_sq]; simp only [squares_eq]

theorem coefficients_le (κ : Fin 128 → ℤ) : ∑ t, (κ t : ℝ) ^ 2 ≤ avg (squares κ) := by
  rw [avg_squares, lift_whole]
  simp only [sq]
  rw [dot_whole _ (conj_whole _)]
  refine sum_le_sum fun t _ => ?_
  rw [show whole (fun t => (κ t : ℝ)) (t.castLE (by omega)) = κ t from dif_pos t.2]
  split_ifs <;> nlinarith [mul_self_nonneg (κ t : ℝ)]

theorem sd_mul {c : ℝ} (hc : 0 ≤ c) (g : Fin 256 → ℝ) : sd (fun j => c * g j) = c * sd g := by
  unfold sd
  rw [avg_mul]
  simp only [← mul_sub, mul_pow]
  rw [avg_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

theorem varpi_pos : 0 < varpi := by have := log_pos one_lt_two; unfold varpi delta; positivity

theorem value_kappa (r : Row) (p : Part) (j : Fin 256) :
    (Glaze.value (p.checked r).kappa j).re = val (fun t => p.kappa t) j / varpi := by
  rw [← value_whole, ← lift_whole, value_re, value_re, sum_div]
  exact sum_congr rfl fun k _ => div_mul_eq_mul_div _ _ _

/-- The first inequality, at the integer scale. -/
theorem first_iff (r : Row) (p : Part) : 49 * avg (p.checked r).kappaSq + 44.76 * sd (p.checked r).kappaSq ≤ (p.checked r).len ^ 2 ↔
    49 * avg (squares p.kappa) + 44.76 * sd (squares p.kappa) ≤ r.Bt ^ 2 := by
  have h := varpi_pos
  have e : (p.checked r).kappaSq = fun j => (varpi ^ 2)⁻¹ * squares p.kappa j := funext fun j => by
    rw [Glaze.Checked.kappaSq, value_kappa, squares, div_pow, inv_mul_eq_div]
  rw [e, avg_mul, sd_mul (by positivity), show (p.checked r).len = r.Bt / varpi from rfl, div_pow, le_div_iff₀ (by positivity)]
  rw [show (49 * ((varpi ^ 2)⁻¹ * avg (squares p.kappa)) + 44.76 * ((varpi ^ 2)⁻¹ * sd (squares p.kappa))) * varpi ^ 2 =
    49 * avg (squares p.kappa) + 44.76 * sd (squares p.kappa) by field_simp]

/-- Among values that come in equal pairs, none passes the mean by more than `√127` deviations. -/
theorem largest {g : Fin 256 → ℝ} (h : ∀ j, g j.rev = g j) (k : Fin 256) : g k ≤ avg g + 11.27 * sd g := by
  set d := fun j => g j - avg g with hd
  have ne : k.rev ≠ k := fun e => by have := congrArg Fin.val e; rw [Fin.val_rev] at this; omega
  have split : ∀ f : Fin 256 → ℝ, f k.rev = f k → ∑ j, f j = 2 * f k + ∑ j ∈ (univ.erase k).erase k.rev, f j := fun f hf => by
    rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ _ (mem_erase.2 ⟨ne, mem_univ _⟩), hf]; ring
  have h0 : ∑ j, d j = 0 := by simp only [hd, sum_sub_distrib, avg]; simp; ring
  have h1 := split d (by simp only [hd, h])
  have h2 := split (fun j => d j ^ 2) (by simp only [hd, h])
  have h3 := sq_sum_le_card_mul_sum_sq (s := (univ.erase k).erase k.rev) (f := d)
  rw [card_erase_of_mem (mem_erase.2 ⟨ne, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h3
  have h4 : sd g ^ 2 = (∑ j, d j ^ 2) / 256 := Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)
  have h5 : d k ^ 2 ≤ (11.27 * sd g) ^ 2 := by
    rw [show ∑ j ∈ (univ.erase k).erase k.rev, d j = -2 * d k by linarith] at h3
    norm_num at h3
    have := sq_nonneg (sd g)
    nlinarith
  have := (abs_le_of_sq_le_sq' h5 (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).2
  simp only [hd] at this; linarith

theorem seventh {κ : Fin 128 → ℤ} {b : ℕ} (h : 49 * avg (squares κ) + 44.76 * sd (squares κ) ≤ b ^ 2) :
    49 * ∑ t, κ t ^ 2 ≤ b ^ 2 ∧ ∀ t, 7 * |κ t| ≤ b := by
  have h1 : 49 * ∑ t, κ t ^ 2 ≤ b ^ 2 := by
    have h2 := coefficients_le κ
    have h3 : 0 ≤ sd (squares κ) := Real.sqrt_nonneg _
    have : 49 * ∑ t, (κ t : ℝ) ^ 2 ≤ b ^ 2 := by linarith
    exact_mod_cast this
  refine ⟨h1, fun t => (abs_le_of_sq_le_sq' ?_ (Int.natCast_nonneg b)).2⟩
  have := single_le_sum (f := fun t => κ t ^ 2) (fun _ _ => sq_nonneg _) (mem_univ t)
  rw [mul_pow, sq_abs]; linarith

end Pingo.Squares
