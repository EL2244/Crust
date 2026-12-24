import Ml87.Pingo.Rate.Proof.Base.Common.Tools.RingConj
import Ml87.Pingo.Rate.Proof.Base.Relation.Affine
import Ml87.Pingo.Rate.Proof.Base.Relation.Batch
import Ml87.Pingo.Rate.Statement.Shape
import Ml87.Glaze.Pingo.Squares.Proof.Roots
-- A copy of `Pingo.Squares.Proof.Roots`, cut to what is used here.
/-! # Self-adjoint elements at the roots, and what a passing part gives -/
noncomputable section
namespace Pingo.Squares
open Finset Coin Relation Real Common.Negacyclic
open Glaze (Elt avg sd)
open Glaze.Proof

/-- An integer element as a real one. -/
abbrev lift (x : Fin 256 → ℤ) : Elt := fun k => x k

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

theorem lift_gram (c : Fin 256 → ℤ) : lift (spin c (adjoint c)) = mul (lift c) (conj (lift c)) := by
  rw [lift_spin]; exact congrArg _ (adjoint_eq c)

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

theorem value_kappa (r : Row) (b : ℕ) (p : Part) (j : Fin 256) :
    (Glaze.value (Ml87.Pingo.checked r b p).kappa j).re = val (fun t => p.kappa t) j / varpi := by
  rw [← value_whole, ← lift_whole, value_re, value_re, sum_div]
  exact sum_congr rfl fun k _ => div_mul_eq_mul_div _ _ _

/-- The first inequality, at the integer scale. -/
theorem first_iff (r : Row) (b : ℕ) (p : Part) : 60 * avg (Ml87.Pingo.checked r b p).kappaSq + 54.9 * sd (Ml87.Pingo.checked r b p).kappaSq ≤ (Ml87.Pingo.checked r b p).len ^ 2 ↔
    60 * avg (squares p.kappa) + 54.9 * sd (squares p.kappa) ≤ r.Bt ^ 2 := by
  have h := varpi_pos
  have e : (Ml87.Pingo.checked r b p).kappaSq = fun j => (varpi ^ 2)⁻¹ * squares p.kappa j := funext fun j => by
    rw [Glaze.Checked.kappaSq, value_kappa, squares, div_pow, inv_mul_eq_div]
  rw [e, avg_mul, sd_mul (by positivity), show (Ml87.Pingo.checked r b p).len = r.Bt / varpi from rfl, div_pow, le_div_iff₀ (by positivity)]
  rw [show (60 * ((varpi ^ 2)⁻¹ * avg (squares p.kappa)) + 54.9 * ((varpi ^ 2)⁻¹ * sd (squares p.kappa))) * varpi ^ 2 =
    60 * avg (squares p.kappa) + 54.9 * sd (squares p.kappa) by field_simp]

theorem seventh {κ : Fin 128 → ℤ} {b : ℕ} (h : 60 * avg (squares κ) + 54.9 * sd (squares κ) ≤ b ^ 2) :
    49 * ∑ t, κ t ^ 2 ≤ b ^ 2 ∧ ∀ t, 7 * |κ t| ≤ b := by
  have h1 : 49 * ∑ t, κ t ^ 2 ≤ b ^ 2 := by
    have h2 := coefficients_le κ
    have h3 : 0 ≤ sd (squares κ) := Real.sqrt_nonneg _
    have h4 : (0 : ℝ) ≤ ∑ t, (κ t : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have : 49 * ∑ t, (κ t : ℝ) ^ 2 ≤ b ^ 2 := by linarith
    exact_mod_cast this
  refine ⟨h1, fun t => (abs_le_of_sq_le_sq' ?_ (Int.natCast_nonneg b)).2⟩
  have := single_le_sum (f := fun t => κ t ^ 2) (fun _ _ => sq_nonneg _) (mem_univ t)
  rw [mul_pow, sq_abs]; linarith

theorem spin_adjoint (c : Fin 256 → ℤ) : JointTest.polyMul c (JointTest.conjugate c) = spin c (adjoint c) :=
  funext fun k => by simp only [spin, Int.cast_id]; rfl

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

end Pingo.Squares
