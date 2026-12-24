import Common.Tools.Norm
/-! # Evaluation at the complex roots of X^256 + 1, and Euclidean norms of products

Parseval's identity over the 128 roots in the upper half plane bounds `‖c v‖₂` by the largest `|c(ζ)|` times `‖v‖₂`. -/
noncomputable section
namespace Common.Spectral
open Classical Finset ComplexConjugate
variable {n m : ℕ}

def om : ℂ := Complex.exp (2 * Real.pi * Complex.I / (512 : ℕ))
theorem om_prim : IsPrimitiveRoot om 512 := Complex.isPrimitiveRoot_exp 512 (by norm_num)
theorem om_ne : om ≠ 0 := Complex.exp_ne_zero _
theorem om_norm : ‖om‖ = 1 := om_prim.norm'_eq_one (by norm_num)
theorem om_conj : conj om = om⁻¹ := (Complex.inv_eq_conj om_norm).symm
theorem om_256 : om ^ 256 = -1 := by
  have h : IsPrimitiveRoot (om ^ 256) 2 := om_prim.pow (by norm_num) (by norm_num)
  exact h.eq_neg_one_of_two_right

/-- The root ζ_j = om^(2j+1) of X^256 + 1. -/
def zz (j : ℕ) : ℂ := om ^ (2 * j + 1)
theorem zz_pow (j : ℕ) : zz j ^ 256 = -1 := by
  unfold zz
  rw [← pow_mul, mul_comm, pow_mul, om_256]
  exact Odd.neg_one_pow ⟨j, rfl⟩
theorem zz_norm (j : ℕ) : ‖zz j‖ = 1 := by simp [zz, om_norm]

theorem orth (k l : Fin 256) :
    ∑ j ∈ Finset.range 256, zz j ^ (k : ℕ) * conj (zz j ^ (l : ℕ)) = if k = l then 256 else 0 := by
  have e : ∀ j, zz j ^ (k : ℕ) * conj (zz j ^ (l : ℕ)) =
      (om ^ (k : ℕ) * om⁻¹ ^ (l : ℕ)) * ((om ^ (k : ℕ) * om⁻¹ ^ (l : ℕ)) ^ 2) ^ j := by
    intro j
    unfold zz
    rw [map_pow, map_pow, om_conj]
    ring
  simp only [e]
  rw [← Finset.mul_sum]
  split_ifs with h
  · subst h
    have : om ^ (k : ℕ) * om⁻¹ ^ (k : ℕ) = 1 := by rw [← mul_pow, mul_inv_cancel₀ om_ne, one_pow]
    rw [this]; simp
  · set r := (om ^ (k : ℕ) * om⁻¹ ^ (l : ℕ)) ^ 2 with hr
    have h512 : om ^ 512 = 1 := om_prim.pow_eq_one
    have h1 : r ^ 256 = 1 := by
      have : r ^ 256 = (om ^ 512) ^ (k : ℕ) * ((om ^ 512)⁻¹) ^ (l : ℕ) := by
        rw [hr, ← inv_pow]; ring
      rw [this, h512]; simp
    have h2 : r ≠ 1 := by
      intro h'
      have h3 : om ^ (2 * (k : ℕ)) = om ^ (2 * (l : ℕ)) := by
        have : r * om ^ (2 * (l : ℕ)) = om ^ (2 * (k : ℕ)) * (om⁻¹ * om) ^ (2 * (l : ℕ)) := by
          rw [hr]; ring
        rw [inv_mul_cancel₀ om_ne, one_pow, mul_one, h', one_mul] at this
        exact this.symm
      have := om_prim.pow_inj (by have := k.2; omega) (by have := l.2; omega) h3
      exact h (Fin.ext (by omega))
    have h4 := geom_sum_mul r 256
    rw [h1, sub_self] at h4
    rw [(mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 h2), mul_zero]

/-- The value at ζ of the polynomial with coefficients x. -/
def ev (x : Fin 256 → ℝ) (ζ : ℂ) : ℂ := ∑ k : Fin 256, (x k : ℂ) * ζ ^ (k : ℕ)

theorem parseval (x : Fin 256 → ℝ) :
    ∑ j ∈ Finset.range 256, ‖ev x (zz j)‖ ^ 2 = 256 * ∑ k, x k ^ 2 := by
  apply Complex.ofReal_injective
  have e : ∀ j, ((‖ev x (zz j)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k : Fin 256, ∑ l : Fin 256, (x k : ℂ) * x l * (zz j ^ (k : ℕ) * conj (zz j ^ (l : ℕ))) := by
    intro j
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ev, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Complex.conj_ofReal]; ring
  rw [Complex.ofReal_sum, Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, orth]
  rw [Finset.sum_eq_single k]
  · simp; ring
  · intro l _ hl; simp [Ne.symm hl]
  · simp

theorem conj_zz (j : ℕ) (hj : j < 256) : conj (zz j) = zz (255 - j) := by
  unfold zz
  have h512 : om ^ 512 = 1 := om_prim.pow_eq_one
  rw [map_pow, om_conj, inv_pow]
  have e : om ^ (2 * (255 - j) + 1) * om ^ (2 * j + 1) = 1 := by
    rw [← pow_add]; convert h512 using 2; omega
  exact (eq_inv_of_mul_eq_one_left e).symm

theorem ev_conj (x : Fin 256 → ℝ) (ζ : ℂ) : ev x (conj ζ) = conj (ev x ζ) := by
  simp [ev, map_sum, map_mul, map_pow, Complex.conj_ofReal]

/-- Parseval at the 128 slots: Σ_{j < 128} |x(ζ_j)|^2 = 128 |x|^2. -/
theorem parseval128 (x : Fin 256 → ℝ) : ∑ j : Fin 128, ‖ev x (zz j)‖ ^ 2 = 128 * ∑ k, x k ^ 2 := by
  have hp := parseval x
  have h2 : ∑ j ∈ Finset.range 256, ‖ev x (zz j)‖ ^ 2 = 2 * ∑ j ∈ Finset.range 128, ‖ev x (zz j)‖ ^ 2 := by
    rw [show 256 = 128 + 128 from rfl, Finset.sum_range_add, two_mul]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [← Complex.norm_conj (ev x (zz j)), ← ev_conj, conj_zz j (by omega)]
    rw [show 128 + (128 - 1 - j) = 255 - j by omega]
  rw [← Finset.sum_range (fun j => ‖ev x (zz j)‖ ^ 2)]
  linarith

/-- The negacyclic product of two real polynomials. -/
def nmul (a f : Fin 256 → ℝ) (k : Fin 256) : ℝ := ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * f e

theorem pow_shift {ζ : ℂ} (h : ζ ^ 256 = -1) (e m : Fin 256) :
    (if e ≤ e + m then ζ ^ ((e + m : Fin 256) : ℕ) else -ζ ^ ((e + m : Fin 256) : ℕ)) =
      ζ ^ (e : ℕ) * ζ ^ (m : ℕ) := by
  rw [← pow_add]
  rcases lt_or_ge ((e : ℕ) + m) 256 with hlt | hge
  · have hv : ((e + m : Fin 256) : ℕ) = e + m := by rw [Fin.val_add]; exact Nat.mod_eq_of_lt hlt
    have hle : e ≤ e + m := by rw [Fin.le_def, hv]; omega
    rw [if_pos hle, hv]
  · have hv : ((e + m : Fin 256) : ℕ) = e + m - 256 := by
      rw [Fin.val_add]; rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have hle : ¬ e ≤ e + m := by rw [Fin.le_def, hv]; omega
    rw [if_neg hle, hv]
    set d := (e : ℕ) + m - 256
    rw [show (e : ℕ) + m = d + 256 by omega, pow_add, h]; ring

theorem ev_nmul (a f : Fin 256 → ℝ) {ζ : ℂ} (h : ζ ^ 256 = -1) : ev (nmul a f) ζ = ev a ζ * ev f ζ := by
  have key : ∀ e : Fin 256, ∑ k : Fin 256, ((if e ≤ k then a (k - e) else -a (k - e) : ℝ) : ℂ) * ζ ^ (k : ℕ)
      = ζ ^ (e : ℕ) * ∑ m : Fin 256, (a m : ℂ) * ζ ^ (m : ℕ) := by
    intro e
    rw [← Fintype.sum_equiv (Equiv.addLeft e)
      (fun m => ((if e ≤ e + m then a (e + m - e) else -a (e + m - e) : ℝ) : ℂ) *
      ζ ^ ((e + m : Fin 256) : ℕ)) _ (fun m => rfl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Equiv.coe_addLeft, add_sub_cancel_left]
    have := pow_shift h e m
    split_ifs at this ⊢ with hle
    · rw [this]; ring
    · rw [show ζ ^ (e : ℕ) * ((a m : ℂ) * ζ ^ (m : ℕ)) = (a m : ℂ) * (ζ ^ (e : ℕ) * ζ ^ (m : ℕ)) by ring, ← this]
      push_cast; ring
  calc ev (nmul a f) ζ
      = ∑ e, (f e : ℂ) * ∑ k, ((if e ≤ k then a (k - e) else -a (k - e) : ℝ) : ℂ) * ζ ^ (k : ℕ) := by
        unfold ev nmul
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ev a ζ * ev f ζ := by
        simp only [key]; unfold ev; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring

/-- Integer coefficients as reals. -/
def toR (f : Fin 256 → ℤ) : Fin 256 → ℝ := fun k => f k

def l2 (x : Fin m → ℂ) : ℝ := √(∑ i, ‖x i‖ ^ 2)
theorem l2_eq (x : Fin m → ℂ) : l2 x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin m))‖ := by
  rw [EuclideanSpace.norm_eq]; rfl
theorem l2_add (x y : Fin m → ℂ) : l2 (x + y) ≤ l2 x + l2 y := by
  simp only [l2_eq, WithLp.toLp_add]; exact norm_add_le _ _
theorem l2_smul (a : ℂ) (x : Fin m → ℂ) : l2 (a • x) = ‖a‖ * l2 x := by
  simp only [l2_eq, WithLp.toLp_smul, norm_smul]
theorem l2_nonneg (x : Fin m → ℂ) : 0 ≤ l2 x := Real.sqrt_nonneg _
theorem l2_neg (x : Fin m → ℂ) : l2 (-x) = l2 x := by simp [l2]

/-- The Euclidean norm of an integer vector. -/
def nrm (v : Fin m → ℤ) : ℝ := √(square v)
theorem nrm_nonneg (v : Fin m → ℤ) : 0 ≤ nrm v := Real.sqrt_nonneg _
theorem nrm_eq (v : Fin m → ℤ) : nrm v = l2 fun i => (v i : ℂ) := by
  simp only [nrm, l2, square_cast, Complex.norm_intCast, sq_abs]
theorem nrm_add (u v : Fin m → ℤ) : nrm (u + v) ≤ nrm u + nrm v := by
  simp only [nrm_eq]
  refine le_trans (le_of_eq ?_) (l2_add _ _)
  congr 1; funext i; simp
theorem nrm_le {v : Fin m → ℤ} {a : ℕ} (h : square v ≤ a ^ 2) : nrm v ≤ a :=
  Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast h⟩

theorem part_scale (c : Fin 256 → ℤ) (v : Vec n ℤ) (p : Fin n) :
    toR (part (scale c v) p) = nmul (toR c) (toR (part v p)) := by
  funext k
  have h := finProdFinEquiv.symm_apply_apply (p, k)
  rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  simp only [toR, part, scale, ringMul, nmul, h.1, h.2, Int.cast_id, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem square_scale_part {c : Fin 256 → ℤ} {M : ℝ} (h : ∀ j : Fin 128, ‖ev (toR c) (zz j)‖ ≤ M)
    (v : Vec n ℤ) (p : Fin n) : (square (part (scale c v) p) : ℝ) ≤ M ^ 2 * square (part v p) := by
  have h1 := parseval128 (toR (part (scale c v) p))
  have h2 := parseval128 (toR (part v p))
  have h3 : ∑ j : Fin 128, ‖ev (toR (part (scale c v) p)) (zz j)‖ ^ 2 ≤
      M ^ 2 * ∑ j : Fin 128, ‖ev (toR (part v p)) (zz j)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [part_scale, ev_nmul _ _ (zz_pow j), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h j) 2) (by positivity)
  rw [h1, h2] at h3
  simp only [square_cast]
  change ∑ k, toR (part (scale c v) p) k ^ 2 ≤ M ^ 2 * ∑ k, toR (part v p) k ^ 2
  generalize ∑ k, toR (part (scale c v) p) k ^ 2 = a at h3 ⊢
  generalize ∑ k, toR (part v p) k ^ 2 = b at h3 ⊢
  linarith

theorem sqrt_le_mul {a b M : ℝ} (hM : 0 ≤ M) (h : a ≤ M ^ 2 * b) : √a ≤ M * √b := by
  refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM]

theorem nrm_scale_part {c : Fin 256 → ℤ} {M : ℝ} (h : ∀ j : Fin 128, ‖ev (toR c) (zz j)‖ ≤ M)
    (v : Vec n ℤ) (p : Fin n) : nrm (part (scale c v) p) ≤ M * nrm (part v p) :=
  sqrt_le_mul ((norm_nonneg _).trans (h 0)) (square_scale_part h v p)

theorem nrm_scale {c : Fin 256 → ℤ} {M : ℝ} (h : ∀ j : Fin 128, ‖ev (toR c) (zz j)‖ ≤ M)
    (v : Vec n ℤ) : nrm (scale c v) ≤ M * nrm v := by
  refine sqrt_le_mul ((norm_nonneg _).trans (h 0)) ?_
  rw [square_parts, square_parts v]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => square_scale_part h v p

theorem nrm_neg (v : Fin m → ℤ) : nrm (-v) = nrm v := by simp only [nrm, square_neg]
theorem nrm_sub (u v : Fin m → ℤ) : nrm (u - v) ≤ nrm u + nrm v := by rw [sub_eq_add_neg, ← nrm_neg v]; exact nrm_add ..
theorem nrm_rot (g : ZMod 512) (v : Vec n ℤ) : nrm (rot g v) = nrm v := by simp only [nrm, square_rot]
/-- At a root, a polynomial is at most the 1-norm of its coefficients. -/
theorem norm_ev_le (c : Fin 256 → ℤ) (j : ℕ) : ‖ev (toR c) (zz j)‖ ≤ ((∑ k, |c k| : ℤ) : ℝ) := by
  refine (norm_sum_le _ _).trans_eq ?_
  push_cast
  exact sum_congr rfl fun k _ => by rw [norm_mul, norm_pow, zz_norm, one_pow, mul_one, Complex.norm_real, toR, Real.norm_eq_abs]
/-- `‖c v‖₂ ≤ ‖c‖₁ ‖v‖₂`. -/
theorem nrm_scale_le {c : Fin 256 → ℤ} {w : ℕ} (hc : ∑ k, |c k| ≤ w) (v : Vec n ℤ) : nrm (scale c v) ≤ w * nrm v :=
  nrm_scale (fun j => (norm_ev_le c j).trans (by exact_mod_cast hc)) v
/-- Cauchy and Schwarz. -/
theorem abs_dot_le (u v : Fin m → ℤ) : ((|∑ i, u i * v i| : ℤ) : ℝ) ≤ nrm u * nrm v := by
  rw [nrm, nrm, ← Real.sqrt_mul (by positivity), square_cast, square_cast]
  push_cast
  exact Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)
end Common.Spectral
