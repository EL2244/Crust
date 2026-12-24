import Mathlib
noncomputable section
namespace Rime.Lemmas.OneRound.Lat.Nw
open Finset Function
open scoped ComplexConjugate ComplexOrder Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem norm_le_of_parts {z : ℂ} {A : ℝ} (h1 : |z.re| ≤ A) (h2 : |z.im| ≤ A) : ‖z‖ ≤ 1.4143 * A := by
  have hA : 0 ≤ A := (abs_nonneg _).trans h1
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [Complex.sq_norm, Complex.normSq_apply]
  have a1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have a2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith [sq_nonneg A]

def form (M : ι → ι → ℂ) (x : ι → ℂ) : ℝ := (∑ i, ∑ l, conj (x i) * M i l * x l).re

theorem form_small {E : ι → ι → ℂ} {x : ι → ℂ} {ε : ℝ} (h : ∀ i l, x i ≠ 0 → x l ≠ 0 → ‖E i l‖ ≤ ε) :
    |form E x| ≤ ε * (∑ i, ‖x i‖) ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [sq, sum_mul_sum, mul_sum]
  refine sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj]
  by_cases hi : x i = 0
  · simp [hi]
  by_cases hl : x l = 0
  · simp [hl]
  have := h i l hi hl
  calc ‖x i‖ * ‖E i l‖ * ‖x l‖ ≤ ‖x i‖ * ε * ‖x l‖ := by gcongr
    _ = _ := by ring

theorem form_add (M E : ι → ι → ℂ) (x : ι → ℂ) : form (fun i l => M i l + E i l) x = form M x + form E x := by
  simp only [form, mul_add, add_mul, sum_add_distrib, Complex.add_re]

theorem form_step [DecidableEq ι] {M M' : ι → ι → ℂ} {p : ι} {d ε : ℝ} (hd : 0 < d) (hp : M p p = d)
    (hh : ∀ i, M i p = conj (M p i)) (x : ι → ℂ)
    (h : ∀ i l, update x p 0 i ≠ 0 → update x p 0 l ≠ 0 → ‖M' i l - (M i l - conj (M p i) * M p l / d)‖ ≤ ε) :
    form M' (update x p 0) - ε * (∑ i, ‖update x p 0 i‖) ^ 2 ≤ form M x := by
  set y := update x p 0 with hy
  set t := x p
  set v := ∑ l, M p l * y l with hv
  have hx : ∀ i, x i = y i + if i = p then t else 0 := fun i => by
    by_cases e : i = p
    · subst e; simp [y, t]
    · simp [y, e]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have e1 : ∑ i, ∑ l, conj (x i) * M i l * x l =
      ∑ i, ∑ l, conj (y i) * M i l * y l + conj v * t + conj t * v + conj t * d * t := by
    have a : ∀ i, ∑ l, conj (x i) * M i l * x l = ∑ l, conj (x i) * M i l * y l + conj (x i) * M i p * t := fun i => by
      conv_lhs => enter [2, l]; rw [hx l]
      simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    simp only [a]
    conv_lhs => enter [2, i]; rw [hx i]
    simp only [map_add, apply_ite conj, map_zero, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_irrel,
      sum_const_zero, sum_ite_eq', mem_univ, if_true, hp]
    have b : ∑ i, conj (y i) * M i p * t = conj v * t := by
      rw [hv, map_sum, sum_mul]; exact sum_congr rfl fun i _ => by rw [map_mul, hh i]; ring
    have c : ∑ l, conj t * M p l * y l = conj t * v := by
      rw [hv, mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [b, c]; ring
  have e2 : form M y = form M' y + form (fun i l => -(M' i l - (M i l - conj (M p i) * M p l / d))) y +
      (conj v * v / d).re := by
    rw [← form_add]
    have : conj v * v / d = ∑ i, ∑ l, conj (y i) * (conj (M p i) * M p l / d) * y l := by
      rw [hv, map_sum, sum_mul_sum, sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_div]; exact sum_congr rfl fun l _ => by rw [map_mul]; ring
    rw [this, form, form, ← Complex.add_re, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
  have e3 := form_small (x := y) (E := fun i l => -(M' i l - (M i l - conj (M p i) * M p l / d))) (ε := ε)
    fun i l hi hl => by rw [norm_neg]; exact h i l hi hl
  have e4 : 0 ≤ (conj v * t + conj t * v + conj t * d * t + conj v * v / d).re := by
    have : conj v * t + conj t * v + conj t * d * t + conj v * v / d = ((Complex.normSq (d * t + v) / d : ℝ) : ℂ) := by
      push_cast
      rw [Complex.normSq_eq_conj_mul_self, map_add, map_mul, Complex.conj_ofReal]; field_simp; ring
    rw [this, Complex.ofReal_re]
    exact div_nonneg (Complex.normSq_nonneg _) hd.le
  have e5 : form M x = form M y + (conj v * t + conj t * v + conj t * d * t).re := by
    rw [form, form, e1, ← Complex.add_re]; congr 1; ring
  rw [Complex.add_re] at e4
  have := (abs_le.1 e3).1
  linarith

def len (v : ι → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖
theorem len_nonneg (v : ι → ℂ) : 0 ≤ len v := norm_nonneg _
theorem len_sq (v : ι → ℂ) : len v ^ 2 = ∑ i, ‖v i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
theorem len_conj (v : ι → ℂ) : len (fun i => conj (v i)) = len v := by
  rw [← sq_eq_sq₀ (len_nonneg _) (len_nonneg _), len_sq, len_sq]; simp
theorem len_sub (v w : ι → ℂ) : len (fun i => v i - w i) ≤ len v + len w :=
  norm_sub_le (WithLp.toLp 2 v : EuclideanSpace ℂ ι) (WithLp.toLp 2 w)
theorem len_smul (c : ℝ) (hc : 0 ≤ c) (v : ι → ℂ) : len (fun i => c * v i) = c * len v := by
  rw [← sq_eq_sq₀ (len_nonneg _) (mul_nonneg hc (len_nonneg _)), mul_pow, len_sq, len_sq, mul_sum]
  exact sum_congr rfl fun i _ => by rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hc]
theorem norm_dot_le (v w : ι → ℂ) : ‖∑ i, v i * w i‖ ≤ len v * len w := by
  refine (norm_sum_le _ _).trans (abs_le_of_sq_le_sq' ?_ (mul_nonneg (len_nonneg _) (len_nonneg _))).2
  rw [mul_pow, len_sq, len_sq]
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _
def Stretch (W : ι → κ → ℂ) (α : ℝ) : Prop := ∀ x : ι → ℂ, len (fun j => ∑ i, x i * W i j) ≤ α * len x

theorem Stretch.conj {W : ι → κ → ℂ} {α : ℝ} (h : Stretch W α) : Stretch (fun i j => conj (W i j)) α := fun x => by
  have := h fun i => conj (x i)
  rw [len_conj] at this
  rw [← len_conj]
  simpa only [map_sum, map_mul, Complex.conj_conj] using this
theorem Stretch.swap {W : ι → κ → ℂ} {α : ℝ} (hα : 0 ≤ α) (h : Stretch W α) : Stretch (fun j i => W i j) α := fun y => by
  set z : ι → ℂ := fun i => ∑ j, y j * W i j with hz
  have e : ((len z ^ 2 : ℝ) : ℂ) = ∑ j, y j * ∑ i, conj (z i) * W i j := by
    rw [len_sq]
    push_cast
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.conj_mul', show z i = ∑ j, y j * W i j from rfl, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h1 : len z ^ 2 ≤ len y * (α * len z) := by
    have a := norm_dot_le y fun j => ∑ i, conj (z i) * W i j
    rw [← e, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at a
    have b := h fun i => conj (z i)
    rw [len_conj] at b
    exact a.trans (mul_le_mul_of_nonneg_left b (len_nonneg _))
  rcases (len_nonneg z).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg hα (len_nonneg _)
  · nlinarith
theorem stretch_of_entries {E : ι → κ → ℂ} {F : ℝ} (hF : 0 ≤ F) (h : ∑ i, ∑ j, ‖E i j‖ ^ 2 ≤ F ^ 2) : Stretch E F :=
  fun x => by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hF (len_nonneg _))).2
    rw [len_sq, mul_pow]
    calc ∑ j, ‖∑ i, x i * E i j‖ ^ 2 ≤ ∑ j, len x ^ 2 * ∑ i, ‖E i j‖ ^ 2 := sum_le_sum fun j _ => by
          rw [← len_sq, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_dot_le x fun i => E i j) 2
      _ = len x ^ 2 * ∑ i, ∑ j, ‖E i j‖ ^ 2 := by rw [← mul_sum, sum_comm]
      _ ≤ _ := by rw [mul_comm]; gcongr
theorem Stretch.near {W S E : ι → κ → ℂ} {α F c : ℝ} (hc : 0 < c) (hW : Stretch W α) (hE : Stretch E F)
    (e : ∀ i j, W i j = c * S i j + E i j) : Stretch S ((α + F) / c) := fun x => by
  have h1 : c * len (fun j => ∑ i, x i * S i j) = len fun j => (∑ i, x i * W i j) - ∑ i, x i * E i j := by
    rw [← len_smul c hc.le]
    congr 1; funext j
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [e]; ring
  have h2 := len_sub (fun j => ∑ i, x i * W i j) fun j => ∑ i, x i * E i j
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith [hW x, hE x]
theorem Stretch.posSemidef [DecidableEq ι] {S : Matrix ι κ ℂ} {α : ℝ} (h : Stretch S α) :
    (((α ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - S * Sᴴ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine Matrix.IsHermitian.sub ?_ (Matrix.isHermitian_mul_conjTranspose_self S)
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
  · have a := h fun i => conj (x i)
    rw [len_conj] at a
    have b := pow_le_pow_left₀ (len_nonneg _) a 2
    rw [mul_pow, len_sq, len_sq] at b
    have e : star x ⬝ᵥ ((((α ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - S * Sᴴ) *ᵥ x) =
        ((α ^ 2 * ∑ i, ‖x i‖ ^ 2 - ∑ j, ‖∑ i, conj (x i) * S i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      push_cast
      congr 1
      · simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum, Pi.star_apply, RCLike.star_def]
        exact sum_congr rfl fun i _ => by rw [← Complex.conj_mul']; ring
      · simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Matrix.conjTranspose_apply]
        refine sum_congr rfl fun j _ => ?_
        rw [← Complex.mul_conj', map_sum]
        congr 1
        exact sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_conj]; ring
    rw [e]
    exact_mod_cast sub_nonneg.2 b
end Rime.Lemmas.OneRound.Lat.Nw
