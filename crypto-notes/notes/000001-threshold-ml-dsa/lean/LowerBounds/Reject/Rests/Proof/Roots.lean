import LowerBounds.Reject.Rests.Proof.Defs
/-! # The ring multiples of a vector at the complex roots -/
noncomputable section
namespace LowerBounds.Reject.Rests
open Real Finset
open LowerBounds.Reject.Masked
open scoped InnerProductSpace

namespace Roots
variable {R n n₀ : ℕ}

/-- The angle of root `j`. -/
def angle (n j : ℕ) : ℝ := (2 * j + 1 : ℕ) * π / n

/-- The real and imaginary parts of the value at root `j`. -/
def atRoot (n j : ℕ) : Matrix (Fin 2) (Fin n) ℝ := fun a b => if a = 0 then cos (angle n j * b) else sin (angle n j * b)

theorem kernel (hn : n = n₀ + n₀) (k l : Fin n) :
    ∑ j : Fin n₀, ∑ a, atRoot n j a k * atRoot n j a l = if k = l then (n₀ : ℝ) else 0 := by
  simp only [Fin.sum_univ_two, atRoot, if_true, one_ne_zero, if_false, ← cos_sub]
  split_ifs with h
  · simp [h]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast k.pos
  set x : ℝ := ((k : ℝ) - l) * π / n with hx
  have hs : sin x ≠ 0 := fun h0 => by
    have hk : (k : ℝ) < n := by exact_mod_cast k.2
    have hl : (l : ℝ) < n := by exact_mod_cast l.2
    have := (sin_eq_zero_iff_of_lt_of_lt (by
      rw [hx, lt_div_iff₀ hn0]; nlinarith [pi_pos, Nat.cast_nonneg (α := ℝ) k]) (by
      rw [hx, div_lt_iff₀ hn0]; nlinarith [pi_pos, Nat.cast_nonneg (α := ℝ) l])).1 h0
    rw [hx, div_eq_zero_iff, mul_eq_zero, sub_eq_zero] at this
    rcases this with (h1 | h1) | h1
    · exact h (Fin.ext (by exact_mod_cast h1))
    · exact pi_ne_zero h1
    · exact hn0.ne' h1
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hs) ?_
  have e : ∀ j : ℕ, 2 * sin x * cos (angle n j * k - angle n j * l) = sin (2 * (j + 1 : ℕ) * x) - sin (2 * j * x) := fun j => by
    rw [sin_sub_sin, show angle n j * k - angle n j * l = (2 * (j + 1 : ℕ) * x + 2 * j * x) / 2 by
      rw [angle, hx]; push_cast; ring]
    congr 3; push_cast; ring
  rw [mul_sum, Fin.sum_univ_eq_sum_range (fun j => 2 * sin x * cos (angle n j * k - angle n j * l)), sum_congr rfl fun j _ => e j,
    sum_range_sub fun j : ℕ => sin (2 * j * x), show 2 * (n₀ : ℝ) * x = ((k : ℤ) - l : ℤ) * π by
      have : (n : ℝ) = 2 * n₀ := by rw [hn]; push_cast; ring
      rw [hx, ← this]; push_cast; field_simp, sin_int_mul_pi]
  simp

theorem parseval (hn : n = n₀ + n₀) (x y : Euc (Fin R × Fin n)) :
    ∑ j : Fin n₀, ⟪app (atRoot n j) x, app (atRoot n j) y⟫_ℝ = n₀ * ⟪x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, app, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  calc _ = ∑ k, ∑ l, (∑ j : Fin n₀, ∑ a, atRoot n j a k * atRoot n j a l) * (y (r, k) * x (r, l)) := by
        simp only [sum_mul]
        rw [← Fintype.sum_prod_type', sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [kernel hn, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, mul_sum]

theorem rot_sum {f : ℝ → ℝ} {t : ℝ} (hf : ∀ y, f (y + t * n) = -f y) (i b : Fin n) :
    ∑ a : Fin n, f (t * a) * rot i a b = f (t * b + t * i) := by
  by_cases h : b.val + i.val < n
  · rw [sum_eq_single ⟨_, h⟩ (fun a _ ha => by
      rw [rot, if_neg fun e => ha (Fin.ext e), if_neg (by omega), mul_zero]) (by simp)]
    simp [rot, mul_add]
  · have h' : b.val + i.val - n < n := by omega
    rw [sum_eq_single ⟨_, h'⟩ (fun a _ ha => by
      rw [rot, if_neg (by omega), if_neg fun e => ha (Fin.ext (by simp only; omega)), mul_zero]) (by simp), rot,
      if_neg (by simp only; omega), if_pos (by simp only; omega), mul_neg_one, ← hf, Nat.cast_sub (not_lt.1 h)]
    congr 1; push_cast; ring

/-- Multiplication by the imaginary unit. -/
def quarter (w : Euc (Fin R × Fin 2)) : Euc (Fin R × Fin 2) := WithLp.toLp 2 fun c => if c.2 = 0 then -w (c.1, 1) else w (c.1, 0)

theorem inner_quarter (w w' : Euc (Fin R × Fin 2)) :
    ⟪w, quarter w'⟫_ℝ = -⟪quarter w, w'⟫_ℝ ∧ ⟪quarter w, quarter w'⟫_ℝ = ⟪w, w'⟫_ℝ := by
  simp only [PiLp.inner_apply, quarter, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type, Fin.sum_univ_two, if_true,
    one_ne_zero, if_false, ← sum_neg_distrib]
  exact ⟨sum_congr rfl fun _ _ => by ring, sum_congr rfl fun _ _ => by ring⟩

theorem quarter_self (w : Euc (Fin R × Fin 2)) : ⟪w, quarter w⟫_ℝ = 0 ∧ ‖quarter w‖ ^ 2 = ‖w‖ ^ 2 :=
  ⟨by linarith [(inner_quarter w w).1, real_inner_comm w (quarter w)], by
    simpa only [real_inner_self_eq_norm_sq] using (inner_quarter w w).2⟩

theorem app_ring (j : ℕ) (u : Euc (Fin R × Fin n)) (c : Fin n → ℝ) : app (atRoot n j) (∑ i, c i • app (rot i) u) =
    (∑ i, c i * cos (angle n j * i)) • app (atRoot n j) u + (∑ i, c i * sin (angle n j * i)) • quarter (app (atRoot n j) u) := by
  ext ⟨r, a⟩
  have e : ∀ i : Fin n, ∑ b, atRoot n j a b * ∑ k, rot i b k * u (r, k) =
      cos (angle n j * i) * app (atRoot n j) u (r, a) + sin (angle n j * i) * quarter (app (atRoot n j) u) (r, a) := fun i => by
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
    have hp : angle n j * n = (2 * j + 1 : ℕ) * π := div_mul_cancel₀ _ hn
    have odd : (-1 : ℝ) ^ (2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    have c1 := rot_sum (f := cos) (t := angle n j) fun y => by rw [hp, cos_add_nat_mul_pi, odd, neg_one_mul]
    have c2 := rot_sum (f := sin) (t := angle n j) fun y => by rw [hp, sin_add_nat_mul_pi, odd, neg_one_mul]
    simp only [← sum_mul]
    fin_cases a <;>
      simp only [app, quarter, atRoot, Fin.zero_eta, Fin.mk_one, one_ne_zero, if_true, if_false, c1, c2, cos_add, sin_add,
        mul_neg, mul_sum, ← sum_neg_distrib, ← sum_add_distrib] <;> exact sum_congr rfl fun _ _ => by ring
  have e2 : app (atRoot n j) (∑ i, c i • app (rot i) u) (r, a) = ∑ i, c i * ∑ b, atRoot n j a b * ∑ k, rot i b k * u (r, k) := by
    simp only [app, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [e2, e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_mul, mul_add, sum_add_distrib, mul_assoc]

end Roots
open Roots

theorem roots_holds : Roots := by
  intro n n₀ hn
  refine ⟨fun j => atRoot n j, fun j => ⟨?_, fun v => ?_⟩, fun R x => ?_⟩
  · rw [sum_comm]; simp [atRoot]
  · have h := parseval (R := 1) hn (WithLp.toLp 2 fun c => v c.2) (WithLp.toLp 2 fun c => v c.2)
    simp only [real_inner_self_eq_norm_sq] at h
    have := (single_le_sum (fun j _ => sq_nonneg _) (mem_univ j)).trans_eq h
    simp only [EuclideanSpace.real_norm_sq_eq, app, Fintype.sum_prod_type, Fin.sum_univ_one] at this
    refine this.trans_eq ?_
    congr 1
    rw [hn]; push_cast; ring
  rcases Nat.eq_zero_or_pos n₀ with rfl | h0
  · subst hn
    exact ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, fun u c => by simp⟩
  have h1 : (0 : ℝ) < n₀ := by exact_mod_cast h0
  have hs : (√n₀)⁻¹ ^ 2 = (n₀ : ℝ)⁻¹ := by rw [inv_pow, sq_sqrt h1.le]
  refine ⟨fun j => ![(√n₀)⁻¹ • app (atRoot n j) x, (√n₀)⁻¹ • quarter (app (atRoot n j) x)],
    fun j => (n₀ : ℝ)⁻¹ * ‖app (atRoot n j) x‖ ^ 2, fun j => ⟨?_, ?_, by positivity⟩, ?_, fun u c => ?_⟩
  · intro i i' h
    fin_cases i <;> fin_cases i' <;>
      simp_all [real_inner_smul_left, real_inner_smul_right, (quarter_self _).1, real_inner_comm _ (quarter _)]
  · intro i
    fin_cases i <;> simp [norm_smul, mul_pow, hs, (quarter_self _).2]
  · simp only [← mul_sum, ← real_inner_self_eq_norm_sq, parseval hn]
    rw [inv_mul_cancel_left₀ h1.ne']
  set y := ∑ i, c i • app (rot i) u with hy
  rw [← inv_mul_cancel_left₀ h1.ne' ⟪x, y⟫_ℝ, ← inv_mul_cancel_left₀ h1.ne' (‖y‖ ^ 2), ← real_inner_self_eq_norm_sq y,
    ← parseval hn, ← parseval hn, mul_sum, mul_sum]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => by positivity)
    (fun j _ => mul_nonneg (by positivity) real_inner_self_nonneg) fun j _ => ?_
  rw [real_inner_self_eq_norm_sq, hy, app_ring, norm_add_sq_real]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, (quarter_self _).1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, (quarter_self _).2, hs,
    (inner_quarter (app _ x) _).1]
  generalize app (atRoot n j) u = w
  generalize ∑ i, c i * cos _ = p
  generalize ∑ i, c i * sin _ = q
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw' : 0 < ‖w‖ ^ 2 := by positivity
  generalize ⟪app (atRoot n j) x, w⟫_ℝ = a
  generalize ⟪quarter (app (atRoot n j) x), w⟫_ℝ = b
  rw [show ((n₀ : ℝ)⁻¹ * a ^ 2 / ‖w‖ ^ 2 + (n₀ : ℝ)⁻¹ * b ^ 2 / ‖w‖ ^ 2) *
      ((n₀ : ℝ)⁻¹ * (p ^ 2 * ‖w‖ ^ 2 + 2 * (q * (p * 0)) + q ^ 2 * ‖w‖ ^ 2)) =
      (n₀ : ℝ)⁻¹ ^ 2 * ((a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2)) by field_simp; ring]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p * b + q * a)]) (sq_nonneg _)

end LowerBounds.Reject.Rests
