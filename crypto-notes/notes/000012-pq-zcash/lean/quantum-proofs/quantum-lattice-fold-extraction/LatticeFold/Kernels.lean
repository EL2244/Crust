import Mathlib
/-! Kernels that multiply the blocks of a density matrix, and the kernel of discrete Gaussian noise. -/
open Finset
noncomputable section
namespace LatticeFold
variable {X : Type} {s : Finset X}

/-- The form G stays below c, whatever diagonal contractions act on its two sides. -/
def Bd (s : Finset X) (G : X → X → ℂ) (c : ℝ) : Prop :=
  ∀ a b : X → ℂ, (∀ m ∈ s, ‖a m‖ ≤ 1) → (∀ m ∈ s, ‖b m‖ ≤ 1) → ‖∑ m ∈ s, ∑ m' ∈ s, a m * b m' * G m m'‖ ≤ c
/-- Multiplying by the kernel k raises such a bound by at most the factor η. -/
def Ker (s : Finset X) (k : X → X → ℂ) (η : ℝ) : Prop :=
  ∀ G c, Bd s G c → Bd s (fun m m' => k m m' * G m m') (η * c)

theorem Bd.nn {G : X → X → ℂ} {c : ℝ} (h : Bd s G c) : 0 ≤ c := (norm_nonneg _).trans (h 0 0 (by simp) (by simp))
theorem Ker.mono {k : X → X → ℂ} {η η' : ℝ} (h : Ker s k η) (l : η ≤ η') : Ker s k η' :=
  fun G c b x y hx hy => (h G c b x y hx hy).trans (mul_le_mul_of_nonneg_right l b.nn)
theorem Ker.zero : Ker s (fun _ _ => 0) 0 := fun G c b x y hx hy => by simp
theorem Ker.add {k l : X → X → ℂ} {η θ : ℝ} (h : Ker s k η) (g : Ker s l θ) : Ker s (fun m m' => k m m' + l m m') (η + θ) :=
  fun G c b x y hx hy => by
    simp only [add_mul, mul_add, sum_add_distrib]
    exact (norm_add_le _ _).trans (add_le_add (h G c b x y hx hy) (g G c b x y hx hy))
theorem Ker.mul {k l : X → X → ℂ} {η θ : ℝ} (h : Ker s k η) (g : Ker s l θ) : Ker s (fun m m' => k m m' * l m m') (η * θ) :=
  fun G c b => by simpa only [mul_assoc] using h _ _ (g G c b)
theorem Ker.rank {a b : X → ℂ} {t : ℂ} (ha : ∀ m ∈ s, ‖a m‖ ≤ 1) (hb : ∀ m ∈ s, ‖b m‖ ≤ 1) :
    Ker s (fun m m' => t * (a m * b m')) ‖t‖ := fun G c h x y hx hy => by
  have := h (fun m => x m * a m) (fun m => y m * b m)
    (fun m k => by rw [norm_mul]; exact mul_le_one₀ (hx m k) (norm_nonneg _) (ha m k))
    (fun m k => by rw [norm_mul]; exact mul_le_one₀ (hy m k) (norm_nonneg _) (hb m k))
  rw [show ∑ m ∈ s, ∑ m' ∈ s, x m * y m' * (t * (a m * b m') * G m m')
    = t * ∑ m ∈ s, ∑ m' ∈ s, x m * a m * (y m' * b m') * G m m' by
      simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring, norm_mul]
  exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
theorem Ker.series {ι : Type} {k : ι → X → X → ℂ} {K : X → X → ℂ} {η : ι → ℝ} {θ : ℝ} (h : ∀ j, Ker s (k j) (η j))
    (hk : ∀ m m', HasSum (fun j => k j m m') (K m m')) (hη : HasSum η θ) : Ker s K θ := fun G c b x y hx hy =>
  HasSum.norm_le_of_bounded (hasSum_sum fun m _ => hasSum_sum fun m' _ => ((hk m m').mul_right (G m m')).mul_left (x m * y m'))
    (hη.mul_right c) fun j => h j G c b x y hx hy
theorem Ker.prod {ι : Type} (t : Finset ι) {k : ι → X → X → ℂ} {η : ℝ} (h : ∀ i, Ker s (fun m m' => k i m m' - 1) η) :
    Ker s (fun m m' => ∏ i ∈ t, k i m m' - 1) ((1 + η) ^ t.card - 1) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Ker.zero
  | insert i t hi ih =>
    have := (((h i).mul ih).add (h i)).add ih
    simp only [prod_insert hi, card_insert_of_notMem hi]
    convert this using 1
    · ext; ring
    · ring

/-- The sum over j of exp(−c(j − x)²). -/
def theta (c x : ℝ) : ℝ := ∑' j : ℤ, Real.exp (-(c * (j - x) ^ 2))

theorem geo {ι : ℝ} (h0 : 0 ≤ ι) (h1 : ι < 1) :
    HasSum (fun j : ℤ => if j = 0 then 0 else ι ^ j.natAbs) (2 * (ι / (1 - ι))) := by
  have a : HasSum (fun n : ℕ => ι ^ (n + 1)) (ι / (1 - ι)) := by
    simpa only [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one h0 h1).mul_left ι
  have b : HasSum (fun n : ℕ => if (n : ℤ) = 0 then 0 else ι ^ (n : ℤ).natAbs) (ι / (1 - ι)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [Nat.cast_add_one_ne_zero, show ∀ n : ℕ, ((n : ℤ) + 1).natAbs = n + 1 from fun n => by omega,
      show ∀ n : ℕ, (n : ℤ) + 1 ≠ 0 from fun n => by omega] using a
  rw [two_mul]
  refine HasSum.of_nat_of_neg_add_one b ?_
  simpa [show ∀ n : ℕ, (-1 + -(n : ℤ)).natAbs = n + 1 from fun n => by omega,
      show ∀ n : ℕ, -1 + -(n : ℤ) ≠ 0 from fun n => by omega] using a

/-- One coordinate: discrete noise damps like continuous noise, up to a kernel of size 2.45·exp(−c/2). -/
theorem ker_theta {c : ℝ} (hc : 18 ≤ c) (sm : ∀ x : ℝ, Summable fun j : ℤ => Real.exp (-(c * (j - x) ^ 2)))
    (θ : X → ℝ) (hθ : ∀ m ∈ s, |θ m| ≤ 1 / 8) :
    Ker s (fun m m' => ((theta c (θ m' - θ m) / theta c 0 / Real.exp (-(c * (θ m' - θ m) ^ 2)) : ℝ) : ℂ) - 1)
      (2.45 * Real.exp (-(c / 2))) := by
  set ι := Real.exp (-(c / 2)) with hι
  have i0 : 0 < ι := Real.exp_pos _
  have i1 : ι ≤ 1 / 10 := by
    rw [hι, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (c / 2)])
  have t1 : 1 ≤ theta c 0 := by
    simpa [theta] using (sm 0).le_tsum 0 fun _ _ => (Real.exp_pos _).le
  have pw : ∀ j : ℤ, ι ^ j.natAbs = Real.exp (-(c / 2 * |(j : ℝ)|)) := fun j => by
    rw [hι, ← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs]; ring_nf
  refine (Ker.series (k := fun (j : ℤ) m m' =>
      ((Real.exp (-(c * j ^ 2) + c / 2 * |(j : ℝ)|) / theta c 0 : ℝ) : ℂ)
        * (((Real.exp (-(2 * c * j * θ m) - c / 4 * |(j : ℝ)|) : ℝ) : ℂ) * ((Real.exp (2 * c * j * θ m' - c / 4 * |(j : ℝ)|) : ℝ) : ℂ))
      + ((-Real.exp (-(c * j ^ 2)) / theta c 0 : ℝ) : ℂ) * ((1 : ℂ) * 1))
    (fun j => ?_) (fun m m' => ?_) ((geo i0.le (by linarith)).mul_left (1 + ι))).mono ?_
  · by_cases j0 : j = 0
    · subst j0; convert Ker.zero (s := s) using 1
      · ext; simp [neg_div]
      · simp
    have j1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs j0
    have e : ∀ m ∈ s, ∀ ε : ℝ, |ε| = 1 → ‖((Real.exp (ε * (2 * c * j * θ m) - c / 4 * |(j : ℝ)|) : ℝ) : ℂ)‖ ≤ 1 := fun m k ε he => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, sub_nonpos]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, he, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * c)]
      nlinarith [mul_le_mul_of_nonneg_left (hθ m k) (show 0 ≤ 2 * c * |(j : ℝ)| by positivity)]
    refine ((Ker.rank (fun m k => by simpa using e m k (-1) (by simp)) (fun m k => by simpa using e m k 1 (by simp))).add
      (Ker.rank (a := fun _ => 1) (b := fun _ => 1) (by simp) (by simp))).mono ?_
    rw [if_neg j0, Complex.norm_real, Complex.norm_real, neg_div, norm_neg, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), add_mul, one_mul, pw, hι, ← Real.exp_add]
    have q : |(j : ℝ)| ≤ j ^ 2 := by rw [← sq_abs]; nlinarith
    refine add_le_add ((div_le_self (by positivity) t1).trans (Real.exp_le_exp.2 ?_))
      ((div_le_self (by positivity) t1).trans (Real.exp_le_exp.2 ?_)) <;> nlinarith
  · have a := ((sm (θ m' - θ m)).hasSum.div_const (theta c 0)).div_const (Real.exp (-(c * (θ m' - θ m) ^ 2)))
    have b := (sm 0).hasSum.div_const (theta c 0)
    rw [show (∑' j : ℤ, Real.exp (-(c * (j - 0) ^ 2))) / theta c 0 = 1 from div_self (a := theta c 0) (by linarith)] at b
    have d := Complex.hasSum_ofReal.2 (a.sub b)
    rw [Complex.ofReal_sub, Complex.ofReal_one] at d
    convert d using 2 with j
    norm_cast
    rw [div_right_comm, ← Real.exp_sub, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
    push_cast
    rw [mul_one, neg_div, ← sub_eq_add_neg, sub_zero]
    congr 3; ring
    rfl
  · rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
end LatticeFold
