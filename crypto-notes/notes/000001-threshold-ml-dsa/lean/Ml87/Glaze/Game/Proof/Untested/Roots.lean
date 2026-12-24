import Ml87.Glaze.Game.Proof.Untested.Plan
import Ml87.Glaze.Steps.Proof.Spectrum
import Ml87.Glaze.Common.Tools.Norm
import Ml87.Glaze.Common.Tools.RingConj
-- A copy of `Glaze.Game.Proof.Untested.Roots` at the constants of ML-DSA-87.
/-! # Least squares on products with challenges -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest Real Glaze.Proof Matrix
open Finset hiding image

theorem roots : Roots := by
  intro c hc j h0
  have h1 := Complex.isPrimitiveRoot_exp 512 (by norm_num)
  have e : root j = Complex.exp (2 * π * Complex.I / (512 : ℕ)) ^ (2 * (j : ℕ) + 1) := by
    rw [← Complex.exp_nat_mul, root]; congr 1; push_cast; ring
  have hζ : IsPrimitiveRoot (root j) 512 := e ▸ h1.pow_of_coprime _ (by
    rw [show 512 = 2 ^ 9 by norm_num]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 (odd_two_mul_add_one _)))
  have hdeg : (minpoly ℚ (root j)).natDegree = 256 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ (by norm_num), Polynomial.natDegree_cyclotomic,
      show 512 = 2 ^ 9 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  have hli : LinearIndependent ℚ fun i : Fin 256 => root j ^ (i : ℕ) := by
    have := linearIndependent_pow (K := ℚ) (root j)
    rwa [hdeg] at this
  have := Fintype.linearIndependent_iff.mp hli (fun i => (c i : ℚ)) (by
    simp only [Rat.smul_def, Rat.cast_intCast]
    simpa only [value, Complex.ofReal_intCast] using h0)
  exact hc (funext fun i => by exact_mod_cast this i)

namespace Squares
/-! ## The normal equations -/
section Gram
variable {ι m : Type} [Fintype ι] [Fintype m] [DecidableEq m] (C : ι → Matrix m m ℝ)
def gram : Matrix m m ℝ := ∑ b, (C b)ᵀ * C b
theorem dot_gram (u w : m → ℝ) : u ⬝ᵥ gram C *ᵥ w = ∑ b, (C b *ᵥ u) ⬝ᵥ (C b *ᵥ w) := by
  rw [gram, sum_mulVec, dotProduct_sum]
  exact sum_congr rfl fun b _ => by rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
variable {C} {lam : ℝ} (pos : 0 < lam) (low : ∀ v : m → ℝ, lam * ∑ k, v k ^ 2 ≤ ∑ b, ∑ k, (C b *ᵥ v) k ^ 2)
include pos low
theorem gram_unit : IsUnit (gram C).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.2 h
  have a := dot_gram C v v
  rw [e, dotProduct_zero] at a
  have b := low v
  simp only [dotProduct, ← sq] at a
  have c : ∑ k, v k ^ 2 ≤ 0 := by nlinarith
  exact hv (funext fun k => pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm ((single_le_sum (fun k _ => sq_nonneg (v k)) (mem_univ k)).trans c) (sq_nonneg _)))
/-- The error at place `k` is a linear form in the noise, with a small squared length. -/
theorem error_form (k : m) : ∃ u : m → ℝ, ∑ b, ∑ i, (C b *ᵥ u) i ^ 2 ≤ lam⁻¹ ∧
    ∀ y : ι → m → ℝ, ((gram C)⁻¹ *ᵥ ∑ b, (C b)ᵀ *ᵥ y b) k = ∑ b, (C b *ᵥ u) ⬝ᵥ y b := by
  have back (z : m → ℝ) : gram C *ᵥ (gram C)⁻¹ *ᵥ z = z := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (gram_unit pos low), one_mulVec]
  refine ⟨(gram C)⁻¹ *ᵥ Pi.single k 1, ?_, fun y => ?_⟩
  · set u := (gram C)⁻¹ *ᵥ Pi.single k 1
    have a := dot_gram C u u
    rw [back, dotProduct_single_one] at a
    simp only [dotProduct, ← sq] at a
    have b := low u
    have c := single_le_sum (fun k _ => sq_nonneg (u k)) (mem_univ k)
    rw [← a] at b ⊢
    rw [inv_eq_one_div, le_div_iff₀ pos]
    by_contra no
    have d : 0 < u k := by by_contra z; nlinarith
    nlinarith
  · set u := (gram C)⁻¹ *ᵥ Pi.single k 1
    set w := (gram C)⁻¹ *ᵥ ∑ b, (C b)ᵀ *ᵥ y b
    have a : w k = u ⬝ᵥ gram C *ᵥ w := by
      rw [dot_gram, sum_congr rfl fun b _ => dotProduct_comm .., ← dot_gram, back, dotProduct_single_one]
    rw [a, back, dotProduct_sum]
    exact sum_congr rfl fun b _ => by rw [dotProduct_mulVec, vecMul_transpose]
end Gram

theorem sum_filterMap {α β M : Type} [AddCommMonoid M] {n : ℕ} (x : Fin n → α) (f : α → Option β) (g : β → M) :
    (((List.ofFn x).filterMap f).map g).sum = ∑ b, (f (x b)).elim 0 g := by
  have all (l : List α) : ((l.filterMap f).map g).sum = (l.map fun a => (f a).elim 0 g).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => cases e : f a <;> simp [List.filterMap_cons, e, ih]
  rw [all, List.map_ofFn, List.sum_ofFn]; rfl
/-- The matrix of a challenge, or zero. -/
def mat (o : Option Chal) : Matrix (Fin 256) (Fin 256) ℝ := o.elim 0 fun c => times fun k => (c k : ℝ)
/-- A polynomial of a vector, on the reals. -/
def slice (y : Common.Vec 7 ℤ) (p : Fin 7) (k : Fin 256) : ℝ := y (finProdFinEquiv (p, k))
theorem slice_scale (c : Chal) (s : Common.Vec 7 ℤ) (p : Fin 7) : slice (scale c s) p = times (fun k => (c k : ℝ)) *ᵥ slice s p := by
  funext k
  simp only [slice, scale, ringMul, Negacyclic.divNat_pair, Negacyclic.modNat_pair, times, mulVec, dotProduct]
  push_cast
  rfl
theorem avg_low {ι : Type} [Fintype ι] (E : ι → Fin 256 → ℝ) (g : Fin 256 → ℝ) {lam : ℝ} (g0 : ∀ j, 0 ≤ g j)
    (h : ∀ j, lam ≤ ∑ b, E b j) : (avg fun j => lam * g j) ≤ ∑ b, avg fun j => E b j * g j := by
  unfold avg
  rw [← sum_div, sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (by norm_num)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h j) (g0 j)
/-- Energy at each root bounds the quadratic form below. -/
theorem low_of_roots {ι : Type} [Fintype ι] (o : ι → Option Chal) {lam : ℝ}
    (h : ∀ j, lam ≤ ∑ b, (o b).elim 0 fun c => ‖value (fun k => (c k : ℝ)) j‖ ^ 2) (v : Fin 256 → ℝ) :
    lam * ∑ k, v k ^ 2 ≤ ∑ b, ∑ k, (mat (o b) *ᵥ v) k ^ 2 := by
  have e (b : ι) : ∑ k, (mat (o b) *ᵥ v) k ^ 2 = avg fun j => ((o b).elim 0 fun c => ‖value (fun k => (c k : ℝ)) j‖ ^ 2) * ‖value v j‖ ^ 2 := by
    cases o b with
    | none => simp [mat, avg]
    | some c => rw [mat, Option.elim_some, sq_times]; simp only [Option.elim_some]
  rw [← avg_value_sq, ← avg_mul]
  exact (avg_low _ _ (fun _ => sq_nonneg _) h).trans_eq (sum_congr rfl fun b _ => (e b).symm)
/-- With no wrap modulo `q`, least squares gives the key plus the rounded error. -/
theorem leastSquares_eq {α : Type} {n : ℕ} (x : Fin n → α) (o : α → Option Chal) (y : α → Common.Vec 7 ℤ) (s : Common.Vec 7 ℤ)
    (short : ∀ b, ∀ c ∈ o (x b), size (y (x b) + scale c s) ≤ q / 2) (unit : IsUnit (gram fun b => mat (o (x b))).det) (i) :
    leastSquares ((List.ofFn x).filterMap fun a => (o a).map fun c => (c, modq (y a) + scale c (modq s))) i =
      s i + round (((gram fun b => mat (o (x b)))⁻¹ *ᵥ ∑ b, (mat (o (x b)))ᵀ *ᵥ slice (y (x b)) i.divNat) i.modNat) := by
  have a (b) : ((o (x b)).map fun c => (c, modq (y (x b)) + scale c (modq s))).elim 0
      (fun a : Heard => (times fun k => (a.1 k : ℝ))ᵀ * times fun k => (a.1 k : ℝ)) = (mat (o (x b)))ᵀ * mat (o (x b)) := by
    cases o (x b) <;> simp [mat]
  have a' (b) : ((o (x b)).map fun c => (c, modq (y (x b)) + scale c (modq s))).elim 0
      (fun a : Heard => (times fun k => (a.1 k : ℝ))ᵀ *ᵥ fun k => (centred a.2 (finProdFinEquiv (i.divNat, k)) : ℝ)) =
      (mat (o (x b)))ᵀ *ᵥ slice (y (x b)) i.divNat + ((mat (o (x b)))ᵀ * mat (o (x b))) *ᵥ slice s i.divNat := by
    cases e : o (x b) with
    | none => simp [mat]
    | some c =>
      simp only [Option.map_some, Option.elim_some, mat, ← modq_scale, ← modq_add, centred_modq _ (short b c e)]
      rw [← mulVec_mulVec, ← slice_scale, ← mulVec_add]
      congr 1; funext k; simp [slice]
  simp only [leastSquares, sum_filterMap, a, a', sum_add_distrib, ← sum_mulVec]
  rw [← gram, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ unit, one_mulVec, Pi.add_apply, slice, Negacyclic.pair_div_mod,
    round_add_intCast, add_comm]
theorem fit_abs {c : Chal} (h : Fit c) : ∑ k, |c k| ≤ (60 : ℕ) := by
  rw [Nat.cast_ofNat, ← h.1]
  refine sum_le_sum fun k _ => ?_
  have := abs_le.1 (h.2.2 k)
  rcases (by omega : c k = -1 ∨ c k = 0 ∨ c k = 1) with e | e | e <;> simp [e]
end Squares
open Squares

theorem exactOne : ExactOne := by
  intro c c' s f f' ne small
  have low := low_of_roots (fun _ : Fin 1 => some (c - c')) (lam := univ.inf' univ_nonempty fun j => ‖value (fun k => ((c - c') k : ℝ)) j‖ ^ 2)
    fun j => (inf'_le _ (mem_univ j)).trans_eq (Fin.sum_univ_one fun _ => _).symm
  have pos : 0 < univ.inf' univ_nonempty fun j => ‖value (fun k => ((c - c') k : ℝ)) j‖ ^ 2 :=
    (lt_inf'_iff _).2 fun j _ => pow_pos (norm_pos_iff.2 (roots _ (sub_ne_zero.2 ne) j)) 2
  funext i
  have := leastSquares_eq (fun _ : Fin 1 => ()) (fun _ => some (c - c')) (fun _ => 0) s (fun _ d hd => ?_) (gram_unit pos low) i
  · rw [show slice 0 i.divNat = 0 from funext fun _ => Int.cast_zero] at this
    simpa [modq_zero] using this
  · cases hd
    have w : ∑ k, |(c - c') k| ≤ (120 : ℕ) := by
      refine (sum_le_sum fun k _ => abs_sub (c k) (c' k)).trans ?_
      have a := fit_abs f; have b := fit_abs f'
      rw [sum_add_distrib]; push_cast at *; linarith
    rw [zero_add]
    exact (size_scale_le w s).trans (by simp only [q]; omega)

end Glaze.Game.Untested.Proof
