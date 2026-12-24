import LatticeFold.NoiseSums
/-! Short preimages collapse. -/
open scoped InnerProductSpace Real ComplexConjugate
open Finset Matrix ZMod QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical
variable {E F K X Lb : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype K] [Fintype X]
  {p : ℕ} [NeZero p] {ν μ : Type} [Fintype ν] [Fintype μ] {V : Lb → X → Prop} {o : Turn F X Lb} {σ β : ℝ}

theorem effect_le {T : F →ₗ[ℂ] F} (h : Pos T) (l : T ≼ 1) (x : F) : ‖T x‖ ≤ ‖x‖ := by
  have a := h.nonneg (x - T x)
  have b := l (T x)
  have c := l x
  have e : ev T (x - T x) = ev T x - 2 * ‖T x‖ ^ 2 + ev T (T x) := by
    simp only [ev, map_sub, inner_sub_left, inner_sub_right, Complex.sub_re, ← h.sym x (T x), nsq]; ring
  rw [ev_one] at b c
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)
theorem keep_inner (T : F →ₗ[ℂ] F) (a b : X → ℂ) (x : F) : ⟪keep V o a x, T (keep V o b x)⟫_ℂ
    = ∑ m ∈ univ.filter (V o.dig), ∑ m' ∈ univ.filter (V o.dig), conj (a m) * b m' * ⟪o.B m x, T (o.B m' x)⟫_ℂ := by
  simp only [keep, map_sum, _root_.map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem keep_norm (h : Orth o.B) (a : X → ℂ) (x : F) :
    ‖keep V o a x‖ ^ 2 = ∑ m ∈ univ.filter (V o.dig), ‖a m‖ ^ 2 * ‖o.B m x‖ ^ 2 := by
  have := keep_inner (V := V) (o := o) 1 a a x
  simp only [Module.End.one_apply] at this
  rw [← nsq, this, Complex.re_sum]
  refine sum_congr rfl fun m k => ?_
  rw [sum_eq_single m (fun m' _ ne => by
    rw [(h.proj m).sym, ← Module.End.mul_apply, h.orth _ _ ne.symm]; simp) (fun e => (e k).elim),
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul, nsq]
theorem keep_le (h : Orth o.B) {a : X → ℂ} (ha : ∀ m ∈ univ.filter (V o.dig), ‖a m‖ ≤ 1) (x : F) :
    ‖keep V o a x‖ ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [keep_norm h]
  exact (sum_le_sum fun m k => mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (ha m k))).trans
    (h.sum_le _ x)
theorem blocks_bd (h : Orth o.B) (k : Pos o.T) (l : o.T ≼ 1) (x : F) :
    Bd (univ.filter (V o.dig)) (fun m m' => ⟪o.B m x, o.T (o.B m' x)⟫_ℂ) (‖x‖ ^ 2) := fun a b ha hb => by
  have := keep_inner (V := V) (o := o) o.T (fun m => conj (a m)) b x
  simp only [Complex.conj_conj] at this
  rw [← this, sq]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (keep_le h (by simpa using ha) x)
    ((effect_le k l _).trans (keep_le h hb x)) (norm_nonneg _) (norm_nonneg _))

variable (r : Reading X Lb ν μ p)
/-- The reduction on one history. -/
def Reading.step (σ β : ℝ) (V : Lb → X → Prop) (o : Turn F X Lb) (x : F) (u : μ → ZMod p) : ℝ :=
  ∫ e, ev o.T (keep V o (r.amp σ β u e false o.dig) x)
    + ev (1 - o.T) (keep V o (r.amp σ β u e true o.dig) x) ∂ProbabilityTheory.stdGaussian _
/-- The filter 𝖿. -/
def Reading.fl (σ β : ℝ) (l : Lb) (m : X) : ℝ := xi p σ β / damp p σ (r.y l m) ^ 2
/-- The part of the output that does not depend on u. -/
def Reading.base (σ β : ℝ) (V : Lb → X → Prop) (o : Turn F X Lb) (x : F) : ℝ :=
  ∑ m ∈ univ.filter (V o.dig), r.fl σ β o.dig m ^ 2 * ‖o.B m x‖ ^ 2 * ((1 - damp p σ (r.y o.dig m + r.y o.dig m)) / 2)

theorem Reading.step_eq (h : Orth o.B) (x : F) (u : μ → ZMod p) : r.step σ β V o x u = r.base σ β V o x +
    (∑ m ∈ univ.filter (V o.dig), ∑ m' ∈ univ.filter (V o.dig), stdAddChar (u ⬝ᵥ (r.res m' - r.res m)) *
      ((r.fl σ β o.dig m * r.fl σ β o.dig m' * damp p σ (r.y o.dig m + r.y o.dig m') : ℝ) * ⟪o.B m x, o.T (o.B m' x)⟫_ℂ)).re := by
  have pt : ∀ e, ev o.T (keep V o (r.amp σ β u e false o.dig) x) + ev (1 - o.T) (keep V o (r.amp σ β u e true o.dig) x)
      = ∑ m ∈ univ.filter (V o.dig), r.fl σ β o.dig m ^ 2 * ‖o.B m x‖ ^ 2
          * ((1 - Real.cos (angle p σ e (r.y o.dig m + r.y o.dig m))) / 2)
        + ∑ m ∈ univ.filter (V o.dig), ∑ m' ∈ univ.filter (V o.dig),
          (stdAddChar (u ⬝ᵥ (r.res m' - r.res m)) * ⟪o.B m x, o.T (o.B m' x)⟫_ℂ).re * (r.fl σ β o.dig m * r.fl σ β o.dig m')
            * Real.cos (angle p σ e (r.y o.dig m + r.y o.dig m')) := fun e => by
    rw [ev_sub, ev_one, keep_norm h, add_comm, sub_add_eq_add_sub, add_sub_assoc, ev, ev, keep_inner, keep_inner,
      ← Complex.sub_re, ← sum_sub_distrib, Complex.re_sum]
    congr 1 <;> refine sum_congr rfl fun m _ => ?_
    · have := Real.sin_sq_add_cos_sq (angle p σ e (r.y o.dig m))
      simp only [Reading.amp, if_true, norm_mul, AddChar.norm_apply, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
        mul_pow, sq_abs, angle_add, Real.cos_add, Reading.fl]
      linear_combination (xi p σ β / damp p σ (r.y o.dig m) ^ 2) ^ 2 * ‖o.B m x‖ ^ 2 / 2 * this
    · rw [← sum_sub_distrib, Complex.re_sum]
      refine sum_congr rfl fun m' _ => ?_
      rw [mul_assoc (Complex.re _), mul_comm (Complex.re _), ← Complex.re_ofReal_mul]
      congr 1
      simp only [Reading.amp, if_true, Bool.false_eq_true, if_false, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← AddChar.map_neg_eq_conj, dotProduct_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, angle_add, Real.cos_add,
        Reading.fl, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg, dotProduct_add, dotProduct_neg]
      linear_combination (((xi p σ β / damp p σ (r.y o.dig m) ^ 2 : ℝ) : ℂ) * ((xi p σ β / damp p σ (r.y o.dig m') ^ 2 : ℝ) : ℂ)
        * (Real.sin (angle p σ e (r.y o.dig m)) : ℂ) * (Real.sin (angle p σ e (r.y o.dig m')) : ℂ) * stdAddChar (u ⬝ᵥ r.res m')
        * stdAddChar (-(u ⬝ᵥ r.res m)) * ⟪o.B m x, o.T (o.B m' x)⟫_ℂ) * Complex.I_mul_I
  have i1 : ∀ (y : EuclideanSpace ℝ μ) (c : ℝ), MeasureTheory.Integrable
      (fun e => c * ((1 - Real.cos (angle p σ e y)) / 2)) (ProbabilityTheory.stdGaussian _) := fun y c =>
    (((MeasureTheory.integrable_const (1 : ℝ)).sub (cos_int (p := p) (σ := σ) y)).div_const 2).const_mul c
  have i2 := fun (y : EuclideanSpace ℝ μ) (c : ℝ) => (cos_int (p := p) (σ := σ) y).const_mul c
  simp only [Reading.step, pt]
  rw [MeasureTheory.integral_add (MeasureTheory.integrable_finsetSum _ fun m _ => i1 _ _)
    (MeasureTheory.integrable_finsetSum _ fun m _ => MeasureTheory.integrable_finsetSum _ fun m' _ => i2 _ _),
    MeasureTheory.integral_finsetSum _ fun m _ => i1 _ _,
    MeasureTheory.integral_finsetSum _ fun m _ => MeasureTheory.integrable_finsetSum _ fun m' _ => i2 _ _, Complex.re_sum]
  congr 1 <;> refine sum_congr rfl fun m _ => ?_
  · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_div,
      MeasureTheory.integral_sub (MeasureTheory.integrable_const _) (cos_int _), cos_mean]; simp
  · rw [MeasureTheory.integral_finsetSum _ fun m' _ => i2 _ _, Complex.re_sum]
    refine sum_congr rfl fun m' _ => ?_
    rw [MeasureTheory.integral_const_mul, cos_mean, mul_left_comm (stdAddChar _), Complex.re_ofReal_mul]; ring

theorem Reading.step_mean {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (w1 : ∑ a, w a = 1) (u : Ω → μ → ZMod p) (h : Orth o.B) (x : F) :
    mean w (fun a => r.step σ β V o x (u a)) = r.base σ β V o x +
    (∑ m ∈ univ.filter (V o.dig), ∑ m' ∈ univ.filter (V o.dig), (∑ a, (w a : ℂ) * stdAddChar (u a ⬝ᵥ (r.res m' - r.res m))) *
      ((r.fl σ β o.dig m * r.fl σ β o.dig m' * damp p σ (r.y o.dig m + r.y o.dig m') : ℝ) * ⟪o.B m x, o.T (o.B m' x)⟫_ℂ)).re := by
  simp only [mean, r.step_eq h, mul_add, sum_add_distrib, ← sum_mul, w1, one_mul, ← Complex.re_ofReal_mul, ← Complex.re_sum]
  congr 2
  simp only [mul_sum, sum_mul]
  rw [sum_comm]; refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun m' _ => sum_congr rfl fun _ _ => by ring

theorem Reading.coord {l : Lb} {m : X} (h : ‖r.y l m‖ ≤ β) (i : μ) : |r.val m i - r.x0 l i| ≤ β :=
  (PiLp.norm_apply_le (r.y l m) i).trans h
theorem kernel_eq (y y' : EuclideanSpace ℝ μ) : xi p σ β / damp p σ y ^ 2 * (xi p σ β / damp p σ y' ^ 2) * damp p σ (y + y')
    * damp p σ (y' - y) = xi p σ β ^ 2 := by
  have := parallelogram_law_with_norm ℝ y' y
  have e : damp p σ (y + y') * damp p σ (y' - y) = damp p σ y ^ 2 * damp p σ y' ^ 2 := by
    simp only [damp, ← Real.exp_nat_mul, ← Real.exp_add, add_comm y]
    congr 1; push_cast
    linear_combination (-(2 * π ^ 2 * σ ^ 2) / (p : ℝ) ^ 2) * this
  have a : damp p σ y ≠ 0 := (Real.exp_pos _).ne'
  have b : damp p σ y' ≠ 0 := (Real.exp_pos _).ne'
  rw [mul_assoc, e]; field_simp

theorem Reading.step_unif (hβ : β ≤ p / 8) (hV : ∀ m, V o.dig m → ‖r.y o.dig m‖ ≤ β) (h : Orth o.B) (x : F) :
    unif (r.step σ β V o x) = r.base σ β V o x + xi p σ β ^ 2 * ∑ m ∈ univ.filter (V o.dig), ev o.T (o.B m x) := by
  have c0 : (Fintype.card (μ → ZMod p) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have := r.step_mean (σ := σ) (β := β) (V := V) (w := fun _ : μ → ZMod p => (Fintype.card (μ → ZMod p) : ℝ)⁻¹)
    (by simp [c0]) (fun u => u) h x
  rw [mean, ← mul_sum, mul_comm, ← div_eq_mul_inv] at this
  refine this.trans ?_
  rw [Complex.re_sum, mul_sum]
  congr 1; refine sum_congr rfl fun m k => ?_
  rw [sum_eq_single m (fun m' k' ne => ?_) (fun e => (e k).elim)]
  · have := kernel_eq (p := p) (σ := σ) (β := β) (r.y o.dig m) (r.y o.dig m)
    rw [sub_self, show damp p σ (0 : EuclideanSpace ℝ μ) = 1 by simp [damp], mul_one] at this
    simp only [sub_self, dotProduct_zero, AddChar.map_zero_eq_one, mul_one, sum_const, card_univ,
      nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ c0, Complex.ofReal_one, one_mul,
      Reading.fl, this, Complex.re_ofReal_mul, ev]
  · rw [← mul_sum, unif_char _ fun e => ne (r.inj (funext fun i => ?_)), mul_zero, zero_mul]
    have a := abs_le.1 (r.coord (hV m (mem_filter.1 k).2) i)
    have b := abs_le.1 (r.coord (hV m' (mem_filter.1 k').2) i)
    have d : (p : ℤ) ∣ r.val m' i - r.val m i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by
      simpa [Reading.res] using congrFun e i)
    have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
    refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd d ?_)
    have : |(r.val m' i : ℝ) - r.val m i| < p := abs_lt.2 ⟨by linarith, by linarith⟩
    exact_mod_cast this

theorem Reading.step_real (hσ : 1 ≤ σ) (hβ : β ≤ p / 8) {B : Matrix ν μ (ZMod p)} (hV : ∀ m, V o.dig m → r.Short B β o.dig m)
    (h : Orth o.B) (k : Pos o.T) (l : o.T ≼ 1) (x : F) (s : ν → ZMod p) :
    |mean (prodw (chiMod σ)) (fun ε => r.step σ β V o x (Bᵀ *ᵥ s + ε)) - r.base σ β V o x - xi p σ β ^ 2 * ev o.T (keep V o 1 x)|
      ≤ xi p σ β ^ 2 * (((1 + 2.45 * Real.exp (-(π ^ 2 * σ ^ 2))) ^ Fintype.card μ - 1) * ‖x‖ ^ 2) := by
  have σ0 : 0 < σ := by linarith
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  have c18 : 18 ≤ 2 * π ^ 2 * σ ^ 2 := by
    nlinarith [Real.pi_gt_three, mul_le_mul (show 9 ≤ π ^ 2 by nlinarith [Real.pi_gt_three]) (one_le_pow₀ hσ (n := 2))
      zero_le_one (by positivity)]
  have kr := Ker.prod (s := univ.filter (V o.dig)) univ (fun i : μ => ker_theta c18 (theta_sm σ0)
    (fun m => (r.val m i - r.x0 o.dig i) / p) fun m a => by
      rw [abs_div, abs_of_pos p0, div_le_iff₀ p0]; linarith [r.coord (hV m (mem_filter.1 a).2).2 i])
    _ _ (blocks_bd h k l x) 1 1 (by simp) (by simp)
  rw [r.step_mean (prodw_one (chiMod_one σ0)) _ h, add_sub_cancel_left, ev, keep_inner, ← Complex.re_ofReal_mul,
    ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (kr.trans_eq ?_) (by positivity)))
  · have nm : ∀ z : ℂ, xi p σ β ^ 2 * ‖z‖ = ‖((xi p σ β ^ 2 : ℝ) : ℂ) * z‖ := fun z => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [nm]; congr 1
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m a => sum_congr rfl fun m' b => ?_
    have z : ∀ ε, (Bᵀ *ᵥ s + ε) ⬝ᵥ (r.res m' - r.res m) = ε ⬝ᵥ fun i => ((r.val m' i - r.val m i : ℤ) : ZMod p) := fun ε => by
      rw [add_dotProduct, mulVec_transpose, ← dotProduct_mulVec, mulVec_sub, (hV m (mem_filter.1 a).2).1,
        (hV m' (mem_filter.1 b).2).1, sub_self, dotProduct_zero, zero_add]
      congr 1; ext i; simp [Reading.res]
    have d : damp p σ (r.y o.dig m' - r.y o.dig m) = ∏ i, Real.exp (-(2 * π ^ 2 * σ ^ 2 *
        ((r.val m' i - r.x0 o.dig i) / p - (r.val m i - r.x0 o.dig i) / p) ^ 2)) := by
      rw [damp, ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq, mul_sum, sum_div, ← sum_neg_distrib]
      congr 1; refine sum_congr rfl fun i _ => ?_
      simp only [Reading.y, PiLp.sub_apply]; ring
    have e := kernel_eq (p := p) (σ := σ) (β := β) (r.y o.dig m) (r.y o.dig m')
    have n0 : damp p σ (r.y o.dig m' - r.y o.dig m) ≠ 0 := (Real.exp_pos _).ne'
    rw [← eq_div_iff n0, d] at e
    simp only [z, noise_char σ0, Reading.fl, e, Pi.one_apply, map_one, one_mul, ← Complex.ofReal_prod, prod_div_distrib _ _]
    have t : ∀ i, (((r.val m' i - r.val m i : ℤ) : ℝ)) / p = (r.val m' i - r.x0 o.dig i) / p - (r.val m i - r.x0 o.dig i) / p :=
      fun i => by push_cast; ring
    simp only [t]; push_cast; ring
  · rw [card_univ]; congr 6; ring
end LatticeFold
