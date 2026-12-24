import Sylvanite.Spec.Lemmas.Math.Projection.Main
/-!
Certificates for the projection bounds, checked by kernel evaluation: rational and natural-number upper bounds on
`exp`, `thUp`, `thCell`, `aCell` and `phi`, the structure `Cert` with `Cert.check`, and `xcheck`, with the soundness
lemmas that give `Good` and `Valid`.
-/
namespace Sylvanite.Math.Projection
open Real Finset

/-- Round up to a multiple of `2⁻⁶⁴`. -/
def ru (x : ℚ) : ℚ := (⌈x * 2 ^ 64⌉ : ℤ) / 2 ^ 64

theorem le_ru (x : ℚ) : x ≤ ru x := by
  unfold ru
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

/-- Taylor polynomial of `exp` of degree 9. -/
def taylor (x : ℚ) : ℚ :=
  1 + x * (1 + x / 2 * (1 + x / 3 * (1 + x / 4 * (1 + x / 5 * (1 + x / 6 * (1 + x / 7 *
    (1 + x / 8 * (1 + x / 9))))))))

theorem taylor_eq (x : ℚ) : (taylor x : ℝ) = ∑ i ∈ range 10, (x : ℝ) ^ i / i.factorial := by
  simp only [taylor, sum_range_succ, range_zero, sum_empty, Nat.factorial]
  push_cast
  ring

theorem one_le_taylor {x : ℚ} (hx : 0 ≤ x) : 1 ≤ taylor x := by
  unfold taylor
  exact le_add_of_nonneg_right (by positivity)

/-- Upper bound on `exp (-x)` for `x ≥ 0`. -/
def expNeg (x : ℚ) : ℚ := ru (ru (1 / taylor (x / 16)) ^ 16)

theorem exp_neg_le {x : ℚ} (hx : 0 ≤ x) : exp (-(x : ℝ)) ≤ expNeg x := by
  have hx' : (0 : ℚ) ≤ x / 16 := by positivity
  have h1 : (taylor (x / 16) : ℝ) ≤ exp ((x : ℝ) / 16) := by
    rw [taylor_eq]; push_cast
    exact Real.sum_le_exp_of_nonneg (by positivity) _
  have h0 : (0 : ℝ) < taylor (x / 16) := by
    have := one_le_taylor hx'
    exact_mod_cast (by linarith : (0 : ℚ) < taylor (x / 16))
  have h2 : exp (-((x : ℝ) / 16)) ≤ (ru (1 / taylor (x / 16)) : ℝ) := by
    calc exp (-((x : ℝ) / 16)) = 1 / exp ((x : ℝ) / 16) := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / (taylor (x / 16) : ℝ) := one_div_le_one_div_of_le h0 h1
      _ = ((1 / taylor (x / 16) : ℚ) : ℝ) := by push_cast; rfl
      _ ≤ _ := by exact_mod_cast le_ru _
  calc exp (-(x : ℝ)) = exp (-((x : ℝ) / 16)) ^ 16 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ (ru (1 / taylor (x / 16)) : ℝ) ^ 16 := pow_le_pow_left₀ (exp_pos _).le h2 _
    _ = ((ru (1 / taylor (x / 16)) ^ 16 : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ _ := by exact_mod_cast le_ru _

/-! The cells use natural numbers only, which the kernel evaluates much faster: `t`, `c`, `μ`
and `u` in units of `1 / M`, values of `theta` in units of `1 / S`. -/

def M : ℕ := 100000
def S : ℕ := 18446744073709551616

theorem M_pos : (0 : ℝ) < M := by norm_num [M]
theorem S_pos : (0 : ℝ) < S := by norm_num [S]
theorem M_pos' : 0 < M := by norm_num [M]
theorem S_pos' : 0 < S := by norm_num [S]

attribute [irreducible] M S

/-- `9! S⁹` times the Taylor polynomial at `y / S`. -/
def taylorN (y : ℕ) : ℕ :=
  362880 * S ^ 9 + y * (362880 * S ^ 8 + y * (181440 * S ^ 7 + y * (60480 * S ^ 6 +
    y * (15120 * S ^ 5 + y * (3024 * S ^ 4 + y * (504 * S ^ 3 + y * (72 * S ^ 2 +
    y * (9 * S + y))))))))

theorem taylorN_eq (y : ℕ) :
    (taylorN y : ℝ) = 362880 * S ^ 9 * ∑ i ∈ range 10, ((y : ℝ) / S) ^ i / i.factorial := by
  have hS := S_pos
  simp only [taylorN, sum_range_succ, range_zero, sum_empty, Nat.factorial]
  push_cast
  field_simp
  ring

theorem taylorN_pos (y : ℕ) : 0 < taylorN y :=
  Nat.add_pos_left (Nat.mul_pos (by norm_num) (pow_pos S_pos' _)) _

attribute [irreducible] taylorN

theorem le_div_add_one (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ (a / b + 1 : ℕ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have := Nat.lt_div_mul_add (a := a) hb
  exact_mod_cast (by nlinarith : a ≤ (a / b + 1) * b)

/-- Upper bound on `S exp (-a / M³)`. -/
def expNegN (a : ℕ) : ℕ :=
  (362880 * S ^ 10 / taylorN (a * S / (16 * M ^ 3)) + 1) ^ 16 / S ^ 15 + 1

theorem exp_neg_le_nat (a : ℕ) : exp (-((a : ℝ) / M ^ 3)) ≤ expNegN a / S := by
  have hS := S_pos
  have hM := M_pos
  unfold expNegN
  generalize hy : a * S / (16 * M ^ 3) = y
  have hy1 : (y : ℝ) / S ≤ (a : ℝ) / M ^ 3 / 16 := by
    have : (y : ℝ) ≤ ((a * S : ℕ) : ℝ) / ((16 * M ^ 3 : ℕ) : ℝ) := hy ▸ Nat.cast_div_le
    push_cast at this
    rw [div_le_iff₀ hS]
    refine this.trans (le_of_eq ?_)
    field_simp
  have hT := taylorN_eq y
  have hT0 := taylorN_pos y
  have hT0' : (0 : ℝ) < taylorN y := by exact_mod_cast hT0
  have h1 : (taylorN y : ℝ) ≤ 362880 * S ^ 9 * exp ((a : ℝ) / M ^ 3 / 16) := by
    rw [hT]
    exact mul_le_mul_of_nonneg_left ((Real.sum_le_exp_of_nonneg (x := (y : ℝ) / S)
      (by positivity) 10).trans (exp_le_exp.2 hy1)) (by positivity)
  generalize hr : 362880 * S ^ 10 / taylorN y + 1 = r
  have h2 : exp (-((a : ℝ) / M ^ 3 / 16)) ≤ (r : ℝ) / S := by
    have h3 := le_div_add_one (362880 * S ^ 10) hT0
    rw [hr, div_le_iff₀ hT0'] at h3
    push_cast at h3
    have h4 := exp_pos ((a : ℝ) / M ^ 3 / 16)
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ h4 hS]
    have h5 : (362880 * S ^ 9 : ℝ) * (1 * S) ≤ 362880 * S ^ 9 * (r * exp ((a : ℝ) / M ^ 3 / 16)) :=
      calc (362880 * S ^ 9 : ℝ) * (1 * S) = 362880 * S ^ 10 := by ring
        _ ≤ r * taylorN y := h3
        _ ≤ r * (362880 * S ^ 9 * exp ((a : ℝ) / M ^ 3 / 16)) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 (by positivity)
  have h6 := le_div_add_one (r ^ 16) (b := S ^ 15) (pow_pos S_pos' _)
  calc exp (-((a : ℝ) / M ^ 3)) = exp (-((a : ℝ) / M ^ 3 / 16)) ^ 16 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ ((r : ℝ) / S) ^ 16 := pow_le_pow_left₀ (exp_pos _).le h2 _
    _ = ((r ^ 16 : ℕ) : ℝ) / (S ^ 15 : ℕ) / S := by push_cast; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right h6 hS.le

attribute [irreducible] expNegN

theorem exp_sq_le_nat (t a : ℕ) :
    exp (-((t : ℝ) / M) * ((a : ℝ) / M) ^ 2) ≤ expNegN (t * a ^ 2) / S := by
  have := exp_neg_le_nat (t * a ^ 2)
  refine le_trans (le_of_eq ?_) this
  congr 1; push_cast; ring

/-- Upper bound on `S * thUp`, given `exp (-t c²) ≤ E / S < 1`. -/
def thUpN (t E a d : ℕ) : ℕ := expNegN (t * a ^ 2) + ((expNegN (t * d ^ 2) + E) * S / (S - E) + 1)

section
variable {t c E : ℕ} (hE : exp (-((t : ℝ) / M) * ((c : ℝ) / M) ^ 2) ≤ E / S) (hE1 : E < S)
include hE hE1

theorem thUp_le (a d : ℕ) : thUp (t / M) (c / M) (a / M) (d / M) ≤ thUpN t E a d / S := by
  have hS := S_pos
  have h1 := exp_sq_le_nat t a
  have h2 := exp_sq_le_nat t d
  have hE1' : (E : ℝ) < S := by exact_mod_cast hE1
  have hE2 : (E : ℝ) / S < 1 := (div_lt_one hS).2 hE1'
  have h3 := le_div_add_one ((expNegN (t * d ^ 2) + E) * S) (b := S - E) (by omega)
  rw [Nat.cast_sub hE1.le] at h3
  unfold thUp thUpN
  rw [Nat.cast_add, add_div _ _ (S : ℝ)]
  refine add_le_add h1 (le_trans ?_ (div_le_div_of_nonneg_right h3 hS.le))
  have h4 : (((expNegN (t * d ^ 2) + E) * S : ℕ) : ℝ) / (S - E) / S =
      (expNegN (t * d ^ 2) / S + E / S) / (1 - E / S) := by
    have : (S : ℝ) - E ≠ 0 := by linarith
    push_cast; field_simp
  rw [h4]
  gcongr

omit hE hE1 in
/-- Upper bound on `S * thCell`. -/
def thCellN (t c E ua ub k : ℕ) : ℕ :=
  if ub * k ≤ c then thUpN t E (ua * k) (c - ub * k) else thUpN t E 0 c

theorem thCell_le (ua ub k : ℕ) :
    thCell (t / M) (c / M) (ua / M) (ub / M) k ≤ thCellN t c E ua ub k / S := by
  have hM := M_pos
  unfold thCell thCellN
  have hiff : ((ub : ℝ) / M * k ≤ c / M) ↔ (ub * k ≤ c) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hM]; norm_cast
  by_cases h : ub * k ≤ c
  · rw [if_pos h, if_pos (hiff.2 h)]
    have := thUp_le hE hE1 (ua * k) (c - ub * k)
    rw [Nat.cast_sub h] at this
    push_cast at this
    rwa [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]
  · rw [if_neg h, if_neg (mt hiff.1 h)]
    simpa using thUp_le hE hE1 0 c

omit hE hE1 in
/-- `∑ i < m, g i`, by plain recursion. -/
def sumTo (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sumTo g m + g m

omit hE hE1 in
theorem sumTo_eq (g : ℕ → ℕ) (m : ℕ) : sumTo g m = ∑ i ∈ range m, g i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumTo, ih, sum_range_succ]

omit hE hE1 in
/-- Upper bound on `4 ^ n * S * aCell`. -/
def aCellN (t c E ua ub n : ℕ) : ℕ :=
  sumTo (fun i => (2 * n).factorial / (i.factorial * (2 * n - i).factorial) *
    thCellN t c E ua ub (i - n + (n - i))) (2 * n + 1)

theorem aCell_le (ua ub n : ℕ) :
    aCell (t / M) (c / M) (ua / M) (ub / M) n ≤ aCellN t c E ua ub n / S / 4 ^ n := by
  unfold aCell aCellN
  rw [sumTo_eq, Nat.cast_sum, sum_div _ _ (S : ℝ)]
  gcongr with i hi
  have hk : ((i : ℤ) - n).natAbs = i - n + (n - i) := by omega
  have hi' : i ≤ 2 * n := by have := mem_range.1 hi; omega
  rw [← Nat.choose_eq_factorial_div_factorial hi', hk, Nat.cast_mul, mul_div_assoc]
  gcongr
  exact thCell_le hE hE1 _ _ _

omit hE hE1 in
/-- Checks `gsum ≤ μ` for `ua ≤ u ≤ ub`, with exponent `n + f / ub²`. -/
def cellOK (t c E μ ua ub : ℕ) : Bool :=
  let n := max 1 (M ^ 2 / ub ^ 2)
  let f := M ^ 2 - n * ub ^ 2
  0 < ub && f ≤ ub ^ 2 &&
    M * ((ub ^ 2 - f) * (4 * aCellN t c E ua ub n) + f * aCellN t c E ua ub (n + 1)) ≤
      μ * (ub ^ 2 * S * 4 ^ (n + 1))

omit hE hE1 in
/-- Checks the cells between consecutive points, then everything above the last point. -/
def cellsOK (t c E μ : ℕ) : ℕ → List ℕ → Bool
  | ua, [] => M * (thUpN t E 0 c + thUpN t E ua (c / 2)) ≤ μ * (2 * S) && 2 ∣ c
  | ua, ub :: l => cellOK t c E μ ua ub && cellsOK t c E μ ub l

theorem cellOK_sound {μ ua ub : ℕ} (ht : 0 < t) (hc : 0 < c) {c' u : ℝ} (hcc : (c : ℝ) / M ≤ c')
    (hu0 : 0 < u) (hau : (ua : ℝ) / M ≤ u) (hbu : u ≤ (ub : ℝ) / M)
    (h : cellOK t c E μ ua ub = true) : gsum (t / M) c' u (max 1 (1 / u ^ 2)) ≤ μ / M := by
  have hM := M_pos
  have hS := S_pos
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, hf⟩, h⟩ := h
  set n := max 1 (M ^ 2 / ub ^ 2) with hn
  set f := M ^ 2 - n * ub ^ 2 with hfd
  have hb' : (0 : ℝ) < ub := by exact_mod_cast hb
  have hf' : (f : ℝ) ≤ (ub : ℝ) ^ 2 := by exact_mod_cast hf
  have hp : (n : ℝ) + f / (ub : ℝ) ^ 2 ≤ max 1 (1 / u ^ 2) := by
    rcases le_total (n * ub ^ 2) (M ^ 2) with hle | hle
    · refine le_trans ?_ (le_max_right _ _)
      have : (n : ℝ) + f / (ub : ℝ) ^ 2 = 1 / ((ub : ℝ) / M) ^ 2 := by
        rw [hfd, Nat.cast_sub hle]; push_cast; field_simp; ring
      rw [this]; gcongr
    · have hf0 : f = 0 := by omega
      rcases le_total (M ^ 2 / ub ^ 2) 1 with h1 | h1
      · rw [hf0, hn, max_eq_left h1]; simp
      · refine le_trans ?_ (le_max_right _ _)
        have h2 : (n : ℝ) ≤ ((M ^ 2 : ℕ) : ℝ) / (ub ^ 2 : ℕ) := by
          rw [hn, max_eq_right h1]; exact Nat.cast_div_le
        have : ((M ^ 2 : ℕ) : ℝ) / (ub ^ 2 : ℕ) = 1 / ((ub : ℝ) / M) ^ 2 := by
          push_cast; field_simp
        rw [hf0, Nat.cast_zero, zero_div, add_zero]
        refine h2.trans (this.trans_le ?_)
        gcongr
  have hf1 : (f : ℝ) / (ub : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hf'
  have h3 := gsum_le_cell (t := t / M) (c := c / M) (by positivity) (by positivity) hcc
    (by positivity) hau hbu (by positivity) hf1 hp
  have h1 := aCell_le hE hE1 ua ub n
  have h2 := aCell_le hE hE1 ua ub (n + 1)
  have h' : (M : ℝ) * (((ub : ℝ) ^ 2 - f) * (4 * aCellN t c E ua ub n) +
      f * aCellN t c E ua ub (n + 1)) ≤ μ * (ub ^ 2 * S * 4 ^ (n + 1)) := by
    have := (Nat.cast_le (α := ℝ)).2 h
    push_cast [Nat.cast_sub hf] at this
    exact this
  have h0 : (0 : ℝ) ≤ 1 - f / (ub : ℝ) ^ 2 := by linarith
  calc _ ≤ _ := h3
    _ ≤ (1 - f / (ub : ℝ) ^ 2) * (aCellN t c E ua ub n / S / 4 ^ n) +
        f / (ub : ℝ) ^ 2 * (aCellN t c E ua ub (n + 1) / S / 4 ^ (n + 1)) := by gcongr
    _ = (((ub : ℝ) ^ 2 - f) * (4 * aCellN t c E ua ub n) + f * aCellN t c E ua ub (n + 1)) /
        (ub ^ 2 * S * 4 ^ (n + 1)) := by field_simp; ring
    _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) hM]; linarith

theorem cellsOK_sound {μ : ℕ} (ht : 0 < t) (hc : 0 < c) {c' u : ℝ} (hcc : (c : ℝ) / M ≤ c')
    (hu0 : 0 < u) (hu : u ≤ c' / 2) (l : List ℕ) :
    ∀ ua : ℕ, (ua : ℝ) / M ≤ u → cellsOK t c E μ ua l = true →
      gsum (t / M) c' u (max 1 (1 / u ^ 2)) ≤ μ / M := by
  have hM := M_pos
  have hS := S_pos
  induction l with
  | nil =>
    intro ua hau h
    simp only [cellsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h, hd⟩ := h
    have h' : (M : ℝ) * (thUpN t E 0 c + thUpN t E ua (c / 2)) ≤ μ * (2 * S) := by
      exact_mod_cast h
    have h1 := thUp_le hE hE1 0 c
    have h2 := thUp_le hE hE1 ua (c / 2)
    rw [Nat.cast_div hd (by norm_num), Nat.cast_ofNat, div_right_comm] at h2
    rw [Nat.cast_zero, zero_div] at h1
    have h3 := gsum_le_head (t := t / M) (c := c / M) (by positivity) (by positivity) hcc
      (by positivity) hau hu (le_max_left 1 (1 / u ^ 2))
    have h4 : ((thUpN t E 0 c : ℝ) / S + thUpN t E ua (c / 2) / S) / 2 ≤ μ / M := by
      rw [← add_div, div_div, div_le_div_iff₀ (by positivity) hM]; linarith
    linarith
  | cons ub l ih =>
    intro ua hau h
    simp only [cellsOK, Bool.and_eq_true] at h
    rcases le_total ((ub : ℝ) / M) u with hbu | hbu
    · exact ih ub hbu h.2
    · exact cellOK_sound hE hE1 ht hc hcc hu0 hau hbu h.1

end

/-- Rational upper bound on `phi`, given `r ≤ √(1 + γ t)`. -/
def phiQ (t c γ r : ℚ) : ℚ :=
  let e := expNeg (t * c ^ 2 / (1 + γ * t))
  (1 + 2 * e / (1 - e)) / r

/-- Side conditions under which `phiQ` bounds `phi`. -/
def phiOK (t c γ r : ℚ) : Bool :=
  0 < r && r ^ 2 ≤ 1 + γ * t && expNeg (t * c ^ 2 / (1 + γ * t)) < 1

theorem phi_le {t c γ r : ℚ} (ht : 0 < t) (h : phiOK t c γ r = true) :
    phi t c γ ≤ phiQ t c γ r ∧ (0 : ℝ) ≤ phiQ t c γ r := by
  simp only [phiOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, hr2⟩, he⟩ := h
  have hs : 0 < 1 + γ * t := lt_of_lt_of_le (by positivity) hr2
  have h1 := exp_neg_le (x := t * c ^ 2 / (1 + γ * t)) (by positivity)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr2' : (r : ℝ) ≤ √(1 + γ * t) := Real.le_sqrt_of_sq_le (by exact_mod_cast hr2)
  have he' : (expNeg (t * c ^ 2 / (1 + γ * t)) : ℝ) < 1 := by exact_mod_cast he
  unfold phi phiQ
  push_cast at h1 ⊢
  rw [← neg_div, ← neg_mul] at h1
  set e : ℝ := ((expNeg (t * c ^ 2 / (1 + γ * t)) : ℚ) : ℝ)
  have h3 := exp_pos (-(t : ℝ) * c ^ 2 / (1 + γ * t))
  have h4 : 0 < e := lt_of_lt_of_le h3 h1
  have h5 : 0 < 1 - e := by linarith
  refine ⟨?_, by positivity⟩
  gcongr

/-- Certificate that `μ / M` bounds `gsum (t / M)` for every period at least `c / M`.
`r₁`, `r₂` are lower bounds on `√(1 + t / M)`, `√(1 - β t / M)`; `u₀` followed by `pts` are the
cell boundaries. -/
structure Cert where
  t : ℕ
  c : ℕ
  μ : ℕ
  β : ℚ
  r₁ : ℚ
  r₂ : ℚ
  u₀ : ℕ
  pts : List ℕ

/-- Checks `gsum ≤ μ` for `0 < u ≤ u₀`. -/
def tailOK (t c μ β r₁ r₂ u₀ : ℚ) : Bool :=
  (0 ≤ β && β * t < 1 && phiOK t c 1 r₁ && phiOK t c (-β) r₂) &&
    phiQ t c 1 r₁ + phiQ t c (-β) r₂ * expNeg (β * (98696 / 10000) / (4 * u₀ ^ 2)) ≤ μ

theorem tailOK_sound {t c μ β r₁ r₂ u₀ : ℚ} (ht : 0 < t) (hc : 0 < c)
    (h : tailOK t c μ β r₁ r₂ u₀ = true) {c' u : ℝ} (hcc : (c : ℝ) ≤ c') (hu : 0 < u)
    (hu0 : u ≤ u₀) : gsum t c' u (max 1 (1 / u ^ 2)) ≤ μ := by
  simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hβ, hβt⟩, hp1⟩, hp2⟩, htail⟩ := h
  have hβ' : (0 : ℝ) ≤ β := by exact_mod_cast hβ
  have hu0' : (0 : ℝ) < u₀ := hu.trans_le hu0
  have h3 := gsum_le_tail (t := t) (c := c) (by exact_mod_cast ht) (by exact_mod_cast hc) hcc
    hu hu0 hβ' (by exact_mod_cast hβt) (le_max_right 1 (1 / u ^ 2))
  obtain ⟨h1, -⟩ := phi_le ht hp1
  obtain ⟨h2, h2'⟩ := phi_le ht hp2
  have h4 := exp_neg_le (x := β * (98696 / 10000) / (4 * u₀ ^ 2)) (by positivity)
  have hpi : (98696 / 10000 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_d6]
  have h5 : exp (-((β : ℝ) * π ^ 2 / (4 * u₀ ^ 2))) ≤
      expNeg (β * (98696 / 10000) / (4 * u₀ ^ 2)) := by
    refine le_trans ?_ h4
    push_cast
    gcongr
  have h6 : ((phiQ t c 1 r₁ + phiQ t c (-β) r₂ *
    expNeg (β * (98696 / 10000) / (4 * u₀ ^ 2)) : ℚ) : ℝ) ≤ μ := by exact_mod_cast htail
  rw [Rat.cast_add, Rat.cast_mul] at h6
  push_cast at h1 h2
  refine h3.trans (le_trans ?_ h6)
  gcongr

def Cert.check (C : Cert) : Bool :=
  let E := expNegN (C.t * C.c ^ 2)
  (0 < C.t && 0 < C.c && E < S) &&
    tailOK (C.t / M) (C.c / M) (C.μ / M) C.β C.r₁ C.r₂ (C.u₀ / M) &&
    cellsOK C.t C.c E C.μ C.u₀ C.pts

theorem Cert.check_sound (C : Cert) (h : C.check = true) :
    Good (C.t / M) (C.c / M) (C.μ / M) := by
  simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ht, hc⟩, hE1⟩, htail⟩, hcells⟩ := h
  intro c' u hcc hu huc
  rcases le_total ((C.u₀ : ℝ) / M) u with h | h
  · exact cellsOK_sound (exp_sq_le_nat _ _) hE1 ht hc hcc hu huc _ _ h hcells
  · have hM := M_pos'
    have := tailOK_sound (c' := c') (u := u) (by positivity) (by positivity) htail
      (by push_cast; exact hcc) hu (by push_cast; exact h)
    push_cast at this
    exact this

/-- Checks `exp (t x) μ ^ k ≤ 2 ^ (-lam)`. -/
def xcheck (k lam : ℕ) (t x μ : ℚ) : Bool :=
  let a := t * x / k
  (0 < k && 0 ≤ a && a ≤ 1 && 0 ≤ μ) &&
    ru ((taylor a + a ^ 10 * 11 / (3628800 * 10)) * μ) ^ k * 2 ^ lam ≤ 1

theorem xcheck_sound {k lam : ℕ} {t x μ : ℚ} (h : xcheck k lam t x μ = true) :
    exp ((t : ℝ) * x) * (μ : ℝ) ^ k ≤ ((2 : ℝ) ^ lam)⁻¹ := by
  simp only [xcheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hk, ha0⟩, ha1⟩, hμ⟩, h⟩ := h
  set a : ℚ := t * x / k with ha
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hμ' : (0 : ℝ) ≤ μ := by exact_mod_cast hμ
  have h1 : exp (a : ℝ) ≤ ((taylor a + a ^ 10 * 11 / (3628800 * 10) : ℚ) : ℝ) := by
    have := Real.exp_bound' (x := (a : ℝ)) (by exact_mod_cast ha0) (by exact_mod_cast ha1)
      (n := 10) (by norm_num)
    rw [Rat.cast_add, taylor_eq]
    refine this.trans (le_of_eq ?_)
    norm_num [Nat.factorial]
  have h2 : exp (a : ℝ) * μ ≤ (ru ((taylor a + a ^ 10 * 11 / (3628800 * 10)) * μ) : ℝ) := by
    refine le_trans ?_ (Rat.cast_le.2 (le_ru _))
    rw [Rat.cast_mul]
    gcongr
  have h3 : exp ((t : ℝ) * x) = exp (a : ℝ) ^ k := by
    rw [← Real.exp_nat_mul, ha]; congr 1; push_cast; field_simp
  have h4 : (ru ((taylor a + a ^ 10 * 11 / (3628800 * 10)) * μ) : ℝ) ^ k * 2 ^ lam ≤ 1 := by
    exact_mod_cast h
  rw [h3, ← mul_pow, ← one_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ h4
  gcongr

theorem Cert.valid (C : Cert) (h : C.check = true) {k lam : ℕ} {c x : ℚ}
    (hx : (c = C.c / M && xcheck k lam (C.t / M) x (C.μ / M)) = true) : Valid k lam c x := by
  have h' := h
  simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq] at h' hx
  obtain ⟨⟨⟨⟨ht, hc⟩, -⟩, -⟩, -⟩ := h'
  obtain ⟨rfl, hx⟩ := hx
  have hM := M_pos'
  have h1 := C.check_sound h
  have h2 := xcheck_sound hx
  push_cast at h2
  exact ⟨by positivity, C.t / M, C.μ / M, by positivity, by push_cast; exact h1, h2⟩

end Sylvanite.Math.Projection
