import Pingo.Squares.Proof.Shape
import Glaze.Proof.KeyCheck

/-! # The map `M` of the nonce, in the ring -/
noncomputable section
namespace Pingo.Scores.Fixed
open Finset hiding val
open Real Matrix Common.Negacyclic Pingo.Relation Pingo.Squares
open Glaze (Elt avg times Checked)
open Glaze.Proof

theorem whole_cast (a : Fin 128 → ℝ) (t : Fin 128) : whole a (t.castLE (by omega)) = a t := dif_pos t.2

theorem value_whole' (a : Fin 128 → ℝ) (j : Fin 256) : Glaze.value (whole a) j = val a j := by
  have h := value_conj (whole a) j
  rw [conj_whole] at h
  rw [← value_whole, Complex.conj_eq_iff_re.1 h.symm]

theorem avg_val_sq (a : Fin 128 → ℝ) : avg (fun j => val a j ^ 2) = ∑ t, a t * ((if t = 0 then 1 else 2) * a t) := by
  have h := avg_value_sq (whole a)
  simp only [value_whole', Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [h]; simp only [sq]
  rw [dot_whole _ (conj_whole a)]; simp only [whole_cast]

theorem val_add (a b : Fin 128 → ℝ) (j : ℕ) : val (a + b) j = val a j + val b j := by
  simp only [val, Pi.add_apply, add_mul, sum_add_distrib]

theorem sum_fold (g : ℕ → ℝ) (h : ∀ j : Fin 256, g j.rev = g j) : ∑ j : Fin 256, g j = 2 * ∑ k : Fin 128, g k := by
  rw [Fin.sum_univ_eq_sum_range g 256, Fin.sum_univ_eq_sum_range g 128, show 256 = 128 + 128 from rfl, sum_range_add, two_mul,
    ← sum_range_reflect fun x => g (128 + x)]
  refine congrArg _ (sum_congr rfl fun k hk => ?_)
  have := mem_range.1 hk
  rw [← h ⟨k, by omega⟩, Fin.val_rev]; congr 1; simp only; omega

/-- From the values at 128 roots back to the coefficients. -/
def back (f : Fin 128 → ℝ) (t : Fin 128) : ℝ := (∑ k, f k * wave k t) / 128

theorem back_val (a : Fin 128 → ℝ) : back (fun k => val a k) = a := funext fun t => by
  have e : ∀ j, val (Pi.single t 1) j = (if t = 0 then 1 else 2) * wave j t := fun j => by
    rw [val, sum_eq_single t (fun s _ hs => by rw [Pi.single_eq_of_ne hs, zero_mul]) (by simp), Pi.single_eq_same, one_mul]
  have h1 := avg_val_sq (a + Pi.single t 1)
  have h2 := avg_val_sq a
  have h3 := avg_val_sq (Pi.single t 1)
  have h4 := sum_fold (fun j => val a j * val (Pi.single t 1) j) fun j => by simp only [val_rev]
  have h5 : ∑ s, (a + Pi.single t 1 : Fin 128 → ℝ) s * ((if s = 0 then 1 else 2) * (a + Pi.single t 1 : Fin 128 → ℝ) s) =
      ∑ s, a s * ((if s = 0 then 1 else 2) * a s) + 2 * ((if t = 0 then 1 else 2) * a t) +
        ∑ s, (Pi.single t 1 : Fin 128 → ℝ) s * ((if s = 0 then 1 else 2) * (Pi.single t 1 : Fin 128 → ℝ) s) := by
    rw [← sum_ite_eq_of_mem' univ t (fun s => 2 * ((if s = 0 then 1 else 2) * a s)) (mem_univ t), ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : s = t
    · subst hs; simp only [Pi.add_apply, Pi.single_eq_same, if_true]; ring
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hs, if_neg hs]; ring
  simp only [avg, val_add, add_sq, sum_add_distrib, mul_assoc, ← mul_sum] at h1 h2 h3
  have h6 : ∑ k : Fin 128, val a k * val (Pi.single t 1) k = (if t = 0 then 1 else 2) * ∑ k : Fin 128, val a k * wave k t := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [e]; ring
  rw [back]
  split_ifs at h5 h6 <;> linarith

theorem val_back (f : Fin 128 → ℝ) (k : Fin 128) : val (back f) k = f k := by
  let A : Matrix (Fin 128) (Fin 128) ℝ := fun k t => (if t = 0 then 1 else 2) * wave k t
  let B : Matrix (Fin 128) (Fin 128) ℝ := fun t k => wave k t / 128
  have hA : ∀ a k, (A *ᵥ a) k = val a k := fun a k => by
    rw [mulVec, dotProduct, val]; exact sum_congr rfl fun t _ => mul_comm _ _
  have hB : ∀ f, B *ᵥ f = back f := fun f => funext fun t => by
    rw [back, sum_div, mulVec, dotProduct]; exact sum_congr rfl fun k _ => by simp only [B]; ring
  have one : B * A = 1 := Matrix.ext_of_mulVec_single fun t => by
    rw [← mulVec_mulVec, one_mulVec, hB, funext (hA _), back_val]
  rw [← hA, ← hB, mulVec_mulVec, mul_eq_one_comm.1 one, one_mulVec]

/-- Each root has a partner among the first 128. -/
theorem value_back (j : Fin 256) : ∃ k : Fin 128, (∀ a, val a j = val a k) ∧ ∀ f, Glaze.value (whole (back f)) j = f k := by
  obtain ⟨k, hk⟩ := fold_root j
  exact ⟨k, hk, fun f => by rw [value_whole', hk, val_back]⟩

theorem value_sub (a b : Elt) (j : Fin 256) : Glaze.value (a - b) j = Glaze.value a j - Glaze.value b j := by
  simp only [Glaze.value, Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
theorem value_add (a b : Elt) (j : Fin 256) : Glaze.value (a + b) j = Glaze.value a j + Glaze.value b j := by
  simp only [Glaze.value, Pi.add_apply, Complex.ofReal_add, add_mul, sum_add_distrib]
theorem value_smul (c : ℝ) (a : Elt) (j : Fin 256) : Glaze.value (c • a) j = c * Glaze.value a j := by
  simp only [Glaze.value, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, mul_sum]
theorem value_sum {ι : Type} (s : Finset ι) (a : ι → Elt) (j : Fin 256) : Glaze.value (∑ p ∈ s, a p) j = ∑ p ∈ s, Glaze.value (a p) j := by
  simp only [Glaze.value, Finset.sum_apply, Complex.ofReal_sum, sum_mul]; exact sum_comm

theorem matrix_ext {A B : Matrix (Fin 256) (Fin 256) ℝ} (h : ∀ u j, Glaze.value (A *ᵥ u) j = Glaze.value (B *ᵥ u) j) : A = B :=
  Matrix.ext_of_mulVec_single fun t => by
    have := avg_value_sq (A *ᵥ Pi.single t 1 - B *ᵥ Pi.single t 1)
    simp only [value_sub, h, sub_self, norm_zero, avg_const, zero_pow two_ne_zero] at this
    exact sub_eq_zero.1 (funext fun k => pow_eq_zero_iff two_ne_zero |>.1
      ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 this.symm k (mem_univ k)))

theorem times_conj (a : Elt) : (times a)ᵀ = times (conj a) := by
  ext k e
  simp only [transpose_apply, times, conj, sub_eq_zero, neg_sub]
  rcases lt_trichotomy k e with h | rfl | h
  · rw [if_pos h.le, if_neg h.not_ge, if_neg h.ne, neg_neg]
  · simp
  · rw [if_neg h.not_ge, if_pos h.le, if_neg h.ne']

variable {r : ℕ} (R : Checked r)

/-- Polynomial `p` of a long vector. -/
def block (v : Fin (r * 256) → ℝ) (p : Fin r) : Elt := fun e => v (finProdFinEquiv (p, e))

theorem sum_blocks (f : Fin (r * 256) → ℝ) : ∑ i, f i = ∑ p, ∑ e, f (finProdFinEquiv (p, e)) := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]

theorem divNat_pair (p : Fin r) (e : Fin 256) : (finProdFinEquiv (p, e)).divNat = p ∧ (finProdFinEquiv (p, e)).modNat = e :=
  Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply (p, e))

theorem transpose_mulVec (v : Fin (r * 256) → ℝ) : R.matrixᵀ *ᵥ v = ∑ p, times (conj (R.poly p)) *ᵥ block v p := funext fun t => by
  rw [Finset.sum_apply]
  rw [mulVec, dotProduct, sum_blocks]
  refine sum_congr rfl fun p _ => ?_
  rw [mulVec, dotProduct]
  refine sum_congr rfl fun e _ => ?_
  rw [← times_conj, transpose_apply, transpose_apply, Checked.matrix, (divNat_pair p e).1, (divNat_pair p e).2]; rfl

/-- `Σ₀⁻¹`. -/
def weigh : Matrix (Fin (r * 256)) (Fin (r * 256)) ℝ := diagonal fun i => (R.dev i.divNat ^ 2)⁻¹

theorem block_weigh (v : Fin (r * 256) → ℝ) (p : Fin r) : block (weigh R *ᵥ v) p = (R.dev p ^ 2)⁻¹ • block v p := funext fun e => by
  simp only [block, weigh, mulVec_diagonal, (divNat_pair p e).1, Pi.smul_apply, smul_eq_mul]

theorem value_pull (v : Fin (r * 256) → ℝ) (j : Fin 256) : Glaze.value (R.matrixᵀ *ᵥ (weigh R *ᵥ v)) j =
    ∑ p, starRingEnd ℂ (Glaze.value (R.poly p) j) * (((R.dev p ^ 2)⁻¹ : ℝ) * Glaze.value (block v p) j) := by
  simp only [transpose_mulVec, value_sum, value_times, value_conj, block_weigh, value_smul]

theorem value_load (u : Elt) (j : Fin 256) : Glaze.value (R.matrixᵀ *ᵥ (weigh R *ᵥ (R.matrix *ᵥ u))) j = R.load j * Glaze.value u j := by
  have e : ∀ p, block (R.matrix *ᵥ u) p = times (R.poly p) *ᵥ u := fun p => funext fun e => by
    rw [block, matrix_mulVec, (divNat_pair p e).1, (divNat_pair p e).2]
  rw [value_pull, Checked.load, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [e, value_times, Complex.ofReal_div, Complex.ofReal_pow, ← Complex.conj_mul', Complex.ofReal_inv]; ring

theorem load_nonneg (j : Fin 256) : 0 ≤ R.load j := sum_nonneg fun _ _ => by positivity

theorem pull_le (v : Fin (r * 256) → ℝ) (j : Fin 256) : ‖Glaze.value (R.matrixᵀ *ᵥ (weigh R *ᵥ v)) j‖ ^ 2 ≤
    R.load j * ∑ p, ‖Glaze.value (block v p) j‖ ^ 2 / R.dev p ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun p => ‖Glaze.value (R.poly p) j‖ / |R.dev p|) fun p => ‖Glaze.value (block v p) j‖ / |R.dev p|
  simp only [div_pow, sq_abs] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans h
  rw [value_pull]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun p _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_div_comm,
    ← sq, sq_abs]; ring

/-- The Euclidean norm of a list of reals. -/
def size {n : ℕ} (v : Fin n → ℝ) : ℝ := ‖(WithLp.toLp 2 v : Glaze.Vec n)‖

theorem size_sq {n : ℕ} (v : Fin n → ℝ) : size v ^ 2 = ∑ i, v i ^ 2 := by
  rw [size, EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
theorem size_add {n : ℕ} (u v : Fin n → ℝ) : size (u + v) ≤ size u + size v := norm_add_le (WithLp.toLp 2 u : Glaze.Vec n) _
theorem size_le {n : ℕ} {v : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∑ i, v i ^ 2 ≤ c ^ 2) : size v ≤ c :=
  (abs_le_of_sq_le_sq' ((size_sq v).trans_le h) hc).2
theorem size_le_of_abs {n : ℕ} {v : Fin n → ℝ} {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) (hn : (n : ℝ) ≤ s ^ 2) (h : ∀ i, |v i| ≤ b) :
    size v ≤ s * b := size_le (by positivity) ((sum_le_card_nsmul _ _ (b ^ 2) fun i _ => sq_le_sq' (abs_le.1 (h i)).1
      (abs_le.1 (h i)).2).trans (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]; gcongr))

variable {R} {σ : ℝ}

theorem matrix_le (hσ : ∀ p, 0 < R.dev p ∧ R.dev p ≤ σ) (u : Elt) :
    ∑ i, (R.matrix *ᵥ u) i ^ 2 ≤ σ ^ 2 * avg fun j => R.load j * ‖Glaze.value u j‖ ^ 2 := by
  rw [← weighted, mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨a, b⟩ := hσ i.divNat
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  gcongr

theorem size_times (hσ : ∀ p, 0 < R.dev p ∧ R.dev p ≤ σ) (σ0 : 0 ≤ σ) {a : Elt} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, R.load j * ‖Glaze.value a j‖ ^ 2 ≤ c ^ 2) (u : Elt) : size (R.matrix *ᵥ (times a *ᵥ u)) ≤ σ * c * size u := by
  refine size_le (mul_nonneg (by positivity) (norm_nonneg _)) ((matrix_le hσ _).trans ?_)
  rw [mul_pow, mul_pow, size_sq, ← avg_value_sq, mul_assoc, ← avg_mul (c ^ 2)]
  refine mul_le_mul_of_nonneg_left (avg_mono fun j => ?_) (sq_nonneg _)
  rw [value_times, norm_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h j) (sq_nonneg _)

theorem size_plain (hσ : ∀ p, 0 < R.dev p ∧ R.dev p ≤ σ) (σ0 : 0 ≤ σ) (h : ∀ j, R.load j ≤ 1) (u : Elt) :
    size (R.matrix *ᵥ u) ≤ σ * size u := by
  refine size_le (mul_nonneg σ0 (norm_nonneg _)) ((matrix_le hσ _).trans ?_)
  rw [mul_pow, size_sq, ← avg_value_sq]
  exact mul_le_mul_of_nonneg_left (avg_mono fun j => mul_le_of_le_one_left (sq_nonneg _) (h j)) (sq_nonneg _)

theorem size_pull (hσ : ∀ p, 0 < R.dev p ∧ R.dev p ≤ σ) (σ0 : 0 ≤ σ) {a : Elt} {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h : ∀ j, R.load j * ‖Glaze.value a j‖ ≤ c) {v : Fin (r * 256) → ℝ} (hv : ∑ i, v i ^ 2 / R.dev i.divNat ^ 2 ≤ s ^ 2) :
    size (R.matrix *ᵥ (times a *ᵥ (R.matrixᵀ *ᵥ (weigh R *ᵥ v)))) ≤ σ * c * s := by
  refine size_le (by positivity) ((matrix_le hσ _).trans ?_)
  have e : avg (fun j => ∑ p, ‖Glaze.value (block v p) j‖ ^ 2 / R.dev p ^ 2) = ∑ i, v i ^ 2 / R.dev i.divNat ^ 2 := by
    rw [sum_blocks, avg, sum_comm, sum_div]
    refine sum_congr rfl fun p _ => ?_
    simp only [(divNat_pair p _).1, ← sum_div]
    rw [div_right_comm]; exact congrArg (· / _) (avg_value_sq (block v p))
  rw [mul_pow, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (avg_mono fun j => ?_) (((avg_mul (c ^ 2) _).trans
    (congrArg _ e)).trans_le (mul_le_mul_of_nonneg_left hv (sq_nonneg _)))) (sq_nonneg _)
  rw [value_times, norm_mul, mul_pow]
  have l := load_nonneg R j
  calc _ ≤ R.load j * (‖Glaze.value a j‖ ^ 2 * (R.load j * ∑ p, ‖Glaze.value (block v p) j‖ ^ 2 / R.dev p ^ 2)) := by
        gcongr; exact pull_le R v j
    _ = (R.load j * ‖Glaze.value a j‖) ^ 2 * ∑ p, ‖Glaze.value (block v p) j‖ ^ 2 / R.dev p ^ 2 := by ring
    _ ≤ _ := by gcongr; exact h j

/-- `M = I - X φ Xᵀ Σ₀⁻¹`. -/
def mapOf (R : Checked r) (φ : Elt) : Matrix (Fin (r * 256)) (Fin (r * 256)) ℝ := 1 - R.matrix * times φ * R.matrixᵀ * weigh R

theorem mapOf_shape (hd : ∀ p, 0 < R.dev p) {φ ι : Elt} (hφ : conj φ = φ) (hι : conj ι = ι)
    (h : ∀ j, 2 * Glaze.value φ j - Glaze.value φ j * R.load j * Glaze.value φ j = Glaze.value ι j * Glaze.value ι j) :
    mapOf R φ * R.cov₀ * (mapOf R φ)ᵀ = R.cov₀ - R.matrix * times ι * (R.matrix * times ι)ᵀ ∧
    ∀ v, ∑ i, (mapOf R φ *ᵥ v) i ^ 2 / R.dev i.divNat ^ 2 ≤ ∑ i, v i ^ 2 / R.dev i.divNat ^ 2 := by
  have a : weigh R * R.cov₀ = 1 := by
    rw [weigh, Checked.cov₀, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun i => inv_mul_cancel₀ (pow_pos (hd _) 2).ne')
  have b : R.cov₀ * weigh R = 1 := mul_eq_one_comm.1 a
  have w : (weigh R)ᵀ = weigh R := diagonal_transpose _
  have core : times φ + times φ - times φ * (R.matrixᵀ * weigh R * R.matrix) * times φ = times ι * times ι :=
    matrix_ext fun u j => by
      simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, value_sub, value_add, value_times, value_load]
      linear_combination h j * Glaze.value u j
  set X := R.matrix; set S := R.cov₀; set V := weigh R; set F := times φ; set I := times ι
  have tF : Fᵀ = F := (times_conj φ).trans (congrArg times hφ)
  have tI : Iᵀ = I := (times_conj ι).trans (congrArg times hι)
  have e1 : mapOf R φ * S = S - X * F * Xᵀ := by
    rw [mapOf, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc _ V, a, Matrix.mul_one]
  have e2 : (mapOf R φ)ᵀ = V * (S - X * F * Xᵀ) := by
    rw [mapOf, transpose_sub, transpose_one, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, w, tF,
      Matrix.mul_sub, a, Matrix.mul_assoc X]
  have e3 : (S - X * F * Xᵀ) * (V * (S - X * F * Xᵀ)) = S - X * I * (X * I)ᵀ := by
    rw [transpose_mul, tI, Matrix.mul_assoc X I, ← Matrix.mul_assoc I, ← core]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, a, b, Matrix.one_mul]
    simp only [Matrix.mul_one]; abel
  refine ⟨by rw [e1, e2, e3], fun v => ?_⟩
  have e4 : mapOf R φ = (S - X * F * Xᵀ) * V := by rw [← e1, Matrix.mul_assoc, b, Matrix.mul_one]
  have q : ∀ y : Fin (r * 256) → ℝ, ∑ i, y i ^ 2 / R.dev i.divNat ^ 2 = y ⬝ᵥ V *ᵥ y := fun y =>
    sum_congr rfl fun i _ => by simp only [V, weigh, mulVec_diagonal]; ring
  have e5 : (mapOf R φ)ᵀ * (V * mapOf R φ) = V - V * (X * I * (X * I)ᵀ) * V := by
    rw [e2]; nth_rewrite 1 [e4]
    rw [show V * (S - X * F * Xᵀ) * (V * ((S - X * F * Xᵀ) * V)) = V * ((S - X * F * Xᵀ) * (V * (S - X * F * Xᵀ))) * V by
      simp only [Matrix.mul_assoc], e3, Matrix.mul_sub, Matrix.sub_mul, a, Matrix.one_mul]
  rw [q, q, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, e5, sub_mulVec, dotProduct_sub, sub_le_self_iff,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← w, vecMul_transpose, w, dotProduct_mulVec,
    ← mulVec_transpose]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

end Pingo.Scores.Fixed
