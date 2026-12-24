import LowerBounds.Reject.Rests.Proof.NumCheck
/-! # One cell of parameters, checked by computing -/
namespace LowerBounds.Reject.Rests.Num
open Real Finset MeasureTheory
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Counts

/-- A cell: the cut `K`, the number `θ` with a bound `l` on its logarithm, a range of `F`, a lower bound on `b₀²`, the shape `k`, and
the centre `y` and degree `n` of a polynomial over the exponential. -/
structure Cell where
  K : ℚ
  θ : ℚ
  l : ℚ
  lo : ℚ
  top : ℚ
  base : ℚ
  y : ℚ
  k : ℕ
  n : ℕ

namespace Cell
variable (c : Cell)

/-- The bound on the share of each polynomial. -/
def w : ℚ := 128 / (49 * c.k)
/-- The bound on `G ε`. -/
def err : ℚ := 1 / (1 - c.w) ^ 2 * 17 * (1 + c.θ * (c.top - 1)) / 2 ^ 64
/-- The bound on `ζ`. -/
def rare : ℚ := 17 * 128 * (1 / expLo (dn ((c.θ - 1 - c.l) / c.w)))
/-- Mills's ratio at `K` from above. -/
def hi : ℚ := 1 / c.K - 1 / c.K ^ 3 + 3 / c.K ^ 5
/-- Mills's ratio at `K` from below. -/
def low : ℚ := 1 / c.K - 1 / c.K ^ 3 + 3 / c.K ^ 5 - 15 / c.K ^ 7
/-- The largest share of `j` signers. -/
def most (j : ℕ) : ℚ := 1 - (17 - j) / (17 * c.top)
/-- The chance of the second tail given the first, from above. -/
def next (j : ℕ) : ℚ :=
  if 0 < rootLo ((1 - c.most j) / 2) then
    min 1 (1 / expLo (dn ((c.K ^ 2 / ((1 + c.most j) / 2) - c.K ^ 2) / 2)) *
      (2 * mills (c.K * rootLo ((1 - c.most j) / 2) / ((1 + c.most j) / 2)) / 2.5066282))
  else 1
/-- The bound on `B_N²`. -/
def weight : ℚ := (∑ j ∈ Icc 1 17, c.next j / j) * (2.5066283 * expHi (c.K ^ 2 / 2) / c.low)
/-- The bound on `x`. -/
def x : ℚ := rootHi c.err + rootHi (c.weight * c.err)
/-- The slope of the exponent. -/
def a : ℚ := dn (c.K + (1 / c.K ^ 2 - 3 / c.K ^ 4) / c.hi)
/-- The curvature of the exponent. -/
def b : ℚ := dn (1 / 2 - 1 / c.K ^ 3 / (2 * c.hi))
/-- The root of the tilted rate. -/
def q : ℚ := rootHi (c.k / (17 ^ 2 * c.lo * c.base) + c.b)
/-- One term of the mean of the polynomial. -/
def term (j i : ℕ) : ℚ := coef c.n j * (-c.y) ^ (j - i) * j.choose i * (c.a / c.q) ^ i * mom c.k i
/-- The terms of even order. -/
def even : ℚ := ∑ j ∈ range (c.n + 1), ∑ i ∈ range (j + 1), if Even i then c.term j i else 0
/-- The terms of odd order. -/
def odd : ℚ := ∑ j ∈ range (c.n + 1), ∑ i ∈ range (j + 1), if Even i then 0 else c.term j i
/-- The bound on `U`. -/
def kept : ℚ := (c.hi / c.low) ^ 2 * (1 / expLo c.y) * ((c.q ^ 2 - c.b) / c.q ^ 2) ^ c.k * (c.even + half c.k * c.odd)

/-- The check for the count `N`. -/
def Ok (N : ℚ) : Prop :=
  2 ≤ c.K ∧ c.K ≤ 11 ∧ 1 < c.θ ∧ c.θ ≤ expLo c.l ∧ 0 ≤ c.l ∧ 0 ≤ dn ((c.θ - 1 - c.l) / c.w) ∧ 3 ≤ c.k ∧ Even c.n ∧ 0 ≤ c.y ∧
    c.y ≤ (c.n + 1) / 2 ∧ 0 < c.lo ∧ 0 < c.base ∧ 1 ≤ c.top ∧ 0 ≤ c.a ∧ 0 ≤ c.b ∧ 0 < c.low ∧ c.odd ≤ 0 ∧ c.x < 1 ∧
    (c.kept / (1 - c.x) + c.rare) / (1 - c.x) < 1 / N

instance (N : ℚ) : Decidable (c.Ok N) := by unfold Ok; infer_instance

variable {c}

theorem w_pos (hk : 3 ≤ c.k) : 0 < (c.w : ℝ) ∧ (c.w : ℝ) < 1 := by
  have : (3 : ℝ) ≤ c.k := by exact_mod_cast hk
  rw [w]; push_cast
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

theorem weight_le {M : ℕ} {v : Fin 17 → Fin M → ℝ} (hK : 2 ≤ c.K) (hK' : c.K ≤ 11) (ht : 1 ≤ c.top) (hl : 0 < c.low)
    (h1 : ∀ h, 1 ≤ v h ⬝ᵥ v h) (hF : factor v ≤ c.top) : weightSq c.K v ≤ c.weight := by
  have K2 : (2 : ℝ) ≤ c.K := by exact_mod_cast hK
  have t0 := tail_pos (c.K : ℝ)
  have inv : 1 / tail c.K ≤ (2.5066283 * expHi (c.K ^ 2 / 2) / c.low : ℚ) := by
    have l0 : (0 : ℝ) < c.low := by exact_mod_cast hl
    have e1 := le_expHi (x := c.K ^ 2 / 2) (by positivity) (by nlinarith)
    have e2 : Gauss.phi c.K * c.low ≤ tail c.K := by rw [low]; push_cast; exact tail_ge K2
    refine (one_div_le_one_div_of_le (mul_pos (Gauss.phi_pos _) l0) e2).trans ?_
    rw [Gauss.phi_eq, neg_div, exp_neg, ← mul_inv, one_div, mul_inv, inv_inv, ← div_eq_mul_inv]
    push_cast at e1 ⊢
    gcongr
    exact root_two_pi.2
  have nx : ∀ j : ℕ, j ∈ Icc 1 17 → ∀ ϱ : ℝ, 0 ≤ ϱ → ϱ ≤ 1 - ((17 : ℕ) - j) / ((17 : ℕ) * c.top) → both c.K ϱ ≤ c.next j / tail c.K := by
    intro j hj ϱ h0 hϱ
    have one : both c.K ϱ ≤ 1 / tail c.K := Witness.Tails.both_le (by linarith) ϱ
    have j17 : (j : ℚ) ≤ 17 := by exact_mod_cast (mem_Icc.1 hj).2
    have m1 : c.most j ≤ 1 := sub_le_self _ (div_nonneg (by linarith) (by linarith))
    have hm : ϱ ≤ c.most j := by rw [most]; push_cast at hϱ ⊢; exact hϱ
    have m0 : 0 ≤ c.most j := by exact_mod_cast h0.trans hm
    rw [next]
    split_ifs with hr
    swap
    · simpa using one
    rw [Rat.cast_min, ← min_div_div_right t0.le, le_min_iff]
    refine ⟨by simpa using one, ?_⟩
    have r2 : (rootLo ((1 - c.most j) / 2) : ℝ) ^ 2 ≤ (1 - c.most j) / 2 := by
      exact_mod_cast rootLo_sq (x := (1 - c.most j) / 2) (by linarith)
    have r0 : (0 : ℝ) < rootLo ((1 - c.most j) / 2) := by exact_mod_cast hr
    have m0' : (0 : ℝ) ≤ c.most j := by exact_mod_cast m0
    refine (both_le (s := (1 + c.most j) / 2) (by linarith) h0 (by linarith) r0 (r2.trans (by linarith))).trans
      (div_le_div_of_nonneg_right ?_ t0.le)
    have d0 : 0 ≤ dn ((c.K ^ 2 / ((1 + c.most j) / 2) - c.K ^ 2) / 2) := div_nonneg (by
      exact_mod_cast Int.floor_nonneg.2 (mul_nonneg (div_nonneg (sub_nonneg.2
        (le_div_self (sq_nonneg _) (by linarith) (by linarith))) zero_le_two) (by positivity))) (by positivity)
    have e1 := exp_neg_le_inv (y := ((c.K : ℝ) ^ 2 / ((1 + c.most j) / 2) - c.K ^ 2) / 2) d0 (by exact_mod_cast dn_le _)
    have e2 := mills_pos (y := c.K * rootLo ((1 - c.most j) / 2) / ((1 + c.most j) / 2)) (by positivity)
    have e3 : ∀ y : ℚ, ((mills y : ℚ) : ℝ) = mills (y : ℝ) := fun y => by unfold mills; push_cast; rfl
    push_cast [e3]
    exact mul_le_mul e1 (div_le_div_of_nonneg_left (by linarith) (by norm_num) root_two_pi.1) (by positivity)
      ((exp_pos _).le.trans e1)
  refine (weightSq_le (by norm_num) h1 hF _ nx).trans ?_
  have s0 : (0 : ℝ) ≤ ∑ j ∈ Icc 1 17, (c.next j : ℝ) / j := sum_nonneg fun j hj => div_nonneg
    ((div_nonneg_iff.1 ((both_nonneg _ 0).trans (nx j hj 0 le_rfl (by
      have j1 : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
      have : (1 : ℝ) ≤ c.top := by exact_mod_cast ht
      push_cast
      rw [sub_nonneg, div_le_one (by positivity)]; linarith)))).elim (·.1) fun h => absurd h.2 (not_le.2 t0)) (Nat.cast_nonneg _)
  rw [weight, Rat.cast_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left inv (by push_cast; exact s0))
  push_cast
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem kept_le {N : ℚ} (h : c.Ok N) {m : ℝ} (hm : (17 ^ 2 * c.lo * c.base : ℚ) ≤ m) :
    Rests.kept c.K m (49 * c.w / (256 : ℕ)) ≤ c.kept := by
  obtain ⟨hK, -, -, -, -, -, hk, hn, y0, hy, hlo, hb, -, a0, b0, l0, od, -, -⟩ := h
  have k0 : (0 : ℝ) < c.k := by exact_mod_cast (by omega : 0 < c.k)
  have m0 : (0 : ℝ) < (17 ^ 2 * c.lo * c.base : ℚ) := by positivity
  have e1 : 1 / (2 * (49 * (c.w : ℝ) / (256 : ℕ))) = c.k := by rw [w]; push_cast; field_simp; norm_num
  have e2 : 1 / (2 * (49 * (c.w : ℝ) / (256 : ℕ)) * m) = c.k / m := by rw [← e1, div_div]
  have q0 : (0 : ℝ) < c.q := by exact_mod_cast rootHi_pos _
  have hq : c.k / m ≤ (c.q : ℝ) ^ 2 - c.b := by
    have : ((c.k / (17 ^ 2 * c.lo * c.base) + c.b : ℚ) : ℝ) ≤ (c.q ^ 2 : ℚ) := Rat.cast_le.2 (le_rootHi_sq _)
    rw [Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow] at this
    linarith [div_le_div_of_nonneg_left k0.le m0 hm]
  have key := Num.kept_le (K := c.K) (C := (c.hi / c.low) ^ 2) (a := c.a) (c := c.b) (y := c.y) k0 (div_pos k0 (m0.trans_le hm))
    (sq_nonneg _) (by exact_mod_cast a0) (by exact_mod_cast b0) q0 hq hn (by simpa using (Rat.cast_le (K := ℝ)).2 hy) fun χ hχ =>
      keep_le (by exact_mod_cast hK) hχ (by rw [hi]; push_cast; rfl) (by rw [low]; push_cast; rfl)
        (by exact_mod_cast dn_le _) (((Rat.cast_le (K := ℝ)).2 (dn_le _)).trans_eq (by push_cast; rfl))
  have nn : 0 ≤ ∫ t, keep c.K √t ∂ProbabilityTheory.gammaMeasure c.k (c.k / m) := integral_nonneg fun _ => keep_nonneg _ _
  have cf : ∀ j, ((coef c.n j : ℚ) : ℝ) = coef c.n j := fun j => by unfold coef; split_ifs <;> push_cast <;> rfl
  have sp : ∑ j ∈ range (c.n + 1), ∑ i ∈ range (j + 1), coef c.n j * (-c.y : ℝ) ^ (j - i) * j.choose i * (c.a / c.q : ℝ) ^ i *
      (Gamma (c.k + i / 2) / Gamma c.k) = c.even + Gamma (c.k + 1 / 2) / Gamma c.k * c.odd := by
    simp only [even, odd, Rat.cast_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [mom_eq (by omega)]
    split_ifs <;> simp only [term] <;> push_cast [cf] <;> ring
  have od' : (c.odd : ℝ) ≤ 0 := by exact_mod_cast od
  have s1 := mul_le_mul_of_nonpos_right (half_le (k := c.k) (by omega)) od'
  have p0 : 0 < (((c.q : ℝ) ^ 2 - c.b) / c.q ^ 2) ^ c.k :=
    pow_pos (div_pos ((div_pos k0 (m0.trans_le hm)).trans_le hq) (by positivity)) _
  have l0' : (0 : ℝ) < c.low := by exact_mod_cast l0
  have h0 : (0 : ℝ) < c.hi := by
    have : c.low ≤ c.hi := sub_le_self _ (by positivity)
    exact_mod_cast l0.trans_le this
  rw [sp, rpow_natCast] at key
  have s0 := nonneg_of_mul_nonneg_right (nn.trans key) (by positivity)
  rw [Rests.kept, e1, e2, kept]
  push_cast
  refine key.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_neg_le_inv y0 le_rfl) (sq_nonneg _))
    p0.le) (by linarith) s0 ?_)
  have := (exp_pos _).le.trans (exp_neg_le_inv (y := c.y) y0 le_rfl)
  positivity

/-- A cell that passes the check bounds the closed form, for either kind of test. -/
theorem sound {N : ℚ} (h : c.Ok N) {M : ℕ} {v : Fin 17 → Fin M → ℝ} (kind : Kind) {base : ℝ} (h1 : ∀ h, 1 ≤ v h ⬝ᵥ v h)
    (hlo : c.lo ≤ factor v) (htop : factor v ≤ c.top) (hb : c.base ≤ base) :
    let ς : ℝ := 49 * c.w / (256 : ℕ)
    let x := (1 + √(weightSq c.K v)) * √(gap kind (17 : ℕ) (factor v) c.w ς c.θ * (1 / 2 ^ 64))
    x < 1 ∧ (Rests.kept c.K ((17 : ℕ) ^ 2 * factor v * base) ς / (1 - x) + Rests.rare kind (17 : ℕ) (256 : ℕ) c.w ς c.θ) / (1 - x) <
      1 / N := by
  intro ς x
  have hU := kept_le h (m := (17 : ℕ) ^ 2 * factor v * base) (by
    have : (0 : ℝ) < c.lo := by exact_mod_cast h.2.2.2.2.2.2.2.2.2.2.1
    have : (0 : ℝ) < c.base := by exact_mod_cast h.2.2.2.2.2.2.2.2.2.2.2.1
    push_cast; gcongr; linarith)
  obtain ⟨hK, hK', hθ, hl, l0, d0, hk, -, -, -, -, -, ht, -, -, lo0, -, hx, fin⟩ := h
  obtain ⟨w0, w1⟩ := w_pos hk
  have θ1 : (1 : ℝ) < c.θ := by exact_mod_cast hθ
  have eς : ς = 49 / 256 * c.w := by simp only [ς]; push_cast; ring
  have F1 : 1 ≤ factor v := by
    rw [factor, le_div_iff₀ (by norm_num)]; simpa using sum_le_sum fun h (_ : h ∈ univ) => h1 h
  have hG : gap kind (17 : ℕ) (factor v) c.w ς c.θ * (1 / 2 ^ 64) ≤ c.err := by
    have g : (1 + ς) / (1 - ς) ^ 2 ≤ 1 / (1 - c.w : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2), eς]
      nlinarith [mul_pos w0 w0, mul_pos (mul_pos w0 w0) (sub_pos.2 w1)]
    have : 0 ≤ (c.θ : ℝ) * (factor v - 1) := mul_nonneg (by linarith) (by linarith)
    cases kind <;> simp only [gap, err, mul_one_div _ ((2 : ℝ) ^ 64)] <;> push_cast <;> gcongr
  have hx0 : x ≤ c.x := by
    have e0 : (0 : ℝ) ≤ c.err := by
      have : (1 : ℝ) ≤ c.top := by exact_mod_cast ht
      have : 0 ≤ (c.θ : ℝ) * (c.top - 1) := mul_nonneg (by linarith) (by linarith)
      rw [err]; push_cast; positivity
    have a1 := sqrt_le_rootHi hG
    have a2 : √(weightSq c.K v) * √(gap kind (17 : ℕ) (factor v) c.w ς c.θ * (1 / 2 ^ 64)) ≤ rootHi (c.weight * c.err) :=
      (mul_le_mul (sqrt_le_sqrt (weight_le hK hK' ht lo0 h1 htop)) (sqrt_le_sqrt hG) (sqrt_nonneg _) (sqrt_nonneg _)).trans
        (by rw [← sqrt_mul' _ e0]; exact sqrt_le_rootHi (by push_cast; rfl))
    simp only [x, Cell.x, add_mul, one_mul, Rat.cast_add]
    linarith
  have hζ : Rests.rare kind (17 : ℕ) (256 : ℕ) c.w ς c.θ ≤ c.rare := by
    have lg : log c.θ ≤ c.l := (log_le_iff_le_exp (by linarith)).2 (le_trans (by exact_mod_cast hl) (expLo_le l0).2)
    have η0 : 0 ≤ (c.θ : ℝ) - 1 - log c.θ := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < c.θ by linarith)]
    have e := exp_neg_le_inv (y := ((c.θ : ℝ) - 1 - log c.θ) / c.w) d0 (le_trans (Rat.cast_le.2 (dn_le _)) (by
      push_cast; gcongr))
    rw [rare]; push_cast
    cases kind
    · simp only [Rests.rare, neg_div]
      have : exp (-((c.θ - 1 - log c.θ) / (2 * ς))) ≤ exp (-((c.θ - 1 - log c.θ) / c.w)) :=
        exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left η0 (by linarith) (by linarith)))
      linarith [exp_pos (-((c.θ - 1 - log c.θ) / c.w : ℝ))]
    · simp only [Rests.rare, neg_div]
      linarith
  have hx1 : (c.x : ℝ) < 1 := by exact_mod_cast hx
  have U0 : 0 ≤ Rests.kept c.K ((17 : ℕ) ^ 2 * factor v * base) ς := integral_nonneg fun _ => keep_nonneg _ _
  have fin' : ((c.kept : ℝ) / (1 - c.x) + c.rare) / (1 - c.x) < 1 / N := by exact_mod_cast fin
  have z0 : 0 ≤ Rests.rare kind (17 : ℕ) (256 : ℕ) c.w ς c.θ := by cases kind <;> simp only [Rests.rare] <;> positivity
  refine ⟨hx0.trans_lt hx1, lt_of_le_of_lt ?_ fin'⟩
  have := U0.trans hU
  have := z0.trans hζ
  have := sub_pos.2 hx1
  gcongr

end Cell
end LowerBounds.Reject.Rests.Num
