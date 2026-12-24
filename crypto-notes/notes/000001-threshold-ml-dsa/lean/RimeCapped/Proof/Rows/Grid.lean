import RimeCapped.Statement.Laws
import Common.Tools.GaussTheta
/-! # The normaliser of a grid lies under the bound of a lattice -/
namespace RimeCapped.Rows
open Classical Finset Real Common Common.Gauss

/-- A nonempty set of integers has a point that is nearest to a. -/
theorem exists_nearest {S : ℤ → Prop} {g₁ : ℤ} (h : S g₁) (a : ℝ) : ∃ g₀, S g₀ ∧ ∀ g, S g → |(g₀ : ℝ) - a| ≤ |(g : ℝ) - a| := by
  have fin : {g : ℤ | S g ∧ |(g : ℝ) - a| ≤ |(g₁ : ℝ) - a|}.Finite :=
    (Set.finite_Icc ⌊a - |(g₁ : ℝ) - a|⌋ ⌈a + |(g₁ : ℝ) - a|⌉).subset fun g hg => by
      have := abs_le.1 hg.2
      exact ⟨Int.floor_le_iff.2 (by linarith [this.1]), Int.le_ceil_iff.2 (by linarith [this.2])⟩
  obtain ⟨g₀, h₀, m⟩ := Set.exists_min_image _ (fun g : ℤ => |(g : ℝ) - a|) fin ⟨g₁, h, le_rfl⟩
  exact ⟨g₀, h₀.1, fun g hg => (le_total _ _).elim (fun l => m g ⟨hg, l⟩) fun l => h₀.2.trans l⟩

/-- The quotient that rounds toward zero separates points at a distance of d or more. -/
theorem tdiv_lt {d x y : ℤ} (hd : 0 < d) (h : x + d ≤ y) (hx : x = 0 ∨ d ≤ |x|) (hy : y = 0 ∨ d ≤ |y|) : x.tdiv d < y.tdiv d := by
  have key : ∀ {u v : ℤ}, 0 ≤ u → u + d ≤ v → u.tdiv d < v.tdiv d := fun {u v} hu huv => by
    rw [Int.tdiv_eq_ediv_of_nonneg hu, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    have := Int.ediv_le_ediv hd huv
    rw [Int.add_ediv_of_dvd_right (dvd_refl d), Int.ediv_self hd.ne'] at this
    omega
  rcases le_total 0 x with x0 | x0
  · exact key x0 h
  rcases le_total y 0 with y0 | y0
  · have := key (u := -y) (v := -x) (by omega) (by omega)
    rw [Int.neg_tdiv, Int.neg_tdiv] at this; omega
  have a : 0 ≤ (-x).tdiv d := Int.tdiv_nonneg (by omega) hd.le
  have b : 0 ≤ y.tdiv d := Int.tdiv_nonneg y0 hd.le
  rw [Int.neg_tdiv] at a
  rcases hy with rfl | hy
  · have := key (u := 0) (v := -x) le_rfl (by omega)
    rw [Int.neg_tdiv] at this; simp at this ⊢; omega
  · have := key (u := 0) (v := y) le_rfl (by rw [abs_of_nonneg y0] at hy; omega)
    simp only [Int.zero_tdiv] at this; omega

theorem between {d : ℤ} (hd : 0 < d) (x : ℤ) : (0 ≤ d * x.tdiv d ∧ d * x.tdiv d ≤ x) ∨ (x ≤ d * x.tdiv d ∧ d * x.tdiv d ≤ 0) := by
  have key : ∀ u : ℤ, 0 ≤ u → 0 ≤ d * u.tdiv d ∧ d * u.tdiv d ≤ u := fun u hu =>
    ⟨mul_nonneg hd.le (Int.tdiv_nonneg hu hd.le), by rw [Int.tdiv_eq_ediv_of_nonneg hu]; exact Int.mul_ediv_self_le hd.ne'⟩
  rcases le_total 0 x with h | h
  · exact .inl (key x h)
  · have := key (-x) (by omega)
    rw [Int.neg_tdiv, mul_neg] at this
    exact .inr ⟨by omega, by omega⟩

/-- A Gaussian sum over points at distances of d or more is at most a sum over a lattice of step d. -/
theorem separated_le {S : ℤ → Prop} {d : ℕ} (hd : 0 < d) (sep : ∀ g g', S g → S g' → g < g' → g + d ≤ g') {s : ℝ} (hs : 0 < s) (a : ℝ) :
    ∑' g : ℤ, (if S g then rho s (g - a) else 0) ≤ s / d * √(2 * π) * (1 + delta (s / d)) := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have dz : (0 : ℤ) < d := by exact_mod_cast hd
  have sd : 0 < s / d := div_pos hs d0
  by_cases ne : ∃ g, S g
  swap
  · simp only [not_exists] at ne
    simp only [ne, if_false, tsum_zero]
    have := delta_nonneg (s / d); positivity
  obtain ⟨g₀, h₀, near⟩ := exists_nearest ne.choose_spec a
  have far : ∀ g, S g → g - g₀ = 0 ∨ (d : ℤ) ≤ |g - g₀| := fun g hg => by
    rcases lt_trichotomy g g₀ with l | l | l
    · have := sep _ _ hg h₀ l; exact .inr (le_abs.2 (.inr (by omega)))
    · exact .inl (by omega)
    · have := sep _ _ h₀ hg l; exact .inr (le_abs.2 (.inl (by omega)))
  refine le_trans (Real.tsum_le_of_sum_le (fun g => by dsimp only; split_ifs; exacts [(rho_pos _ _).le, le_rfl]) fun u => ?_)
    (theta_mem sd le_rfl ((a - g₀) / d)).2
  have inj : Set.InjOn (fun g : ℤ => (g - g₀).tdiv d) (u.filter S) := fun g hg g' hg' e => by
    have hg := (mem_filter.1 hg).2; have hg' := (mem_filter.1 hg').2
    rcases lt_trichotomy g g' with l | l | l
    · have := sep _ _ hg hg' l; exact absurd e (tdiv_lt dz (by omega) (far _ hg) (far _ hg')).ne
    · exact l
    · have := sep _ _ hg' hg l; exact absurd e (tdiv_lt dz (by omega) (far _ hg') (far _ hg)).ne'
  rw [← sum_filter]
  refine le_trans (sum_le_sum fun g hg => ?_) ((sum_image (f := fun k : ℤ => rho (s / d) (k - (a - g₀) / d)) inj).symm.trans_le
    ((summable_rho sd _).sum_le_tsum _ fun _ _ => (rho_pos _ _).le))
  have n := near g (mem_filter.1 hg).2
  have b : |(g₀ : ℝ) + d * ((g - g₀).tdiv d : ℤ) - a| ≤ |(g : ℝ) - a| := by
    have c := between dz (g - g₀)
    generalize (g - g₀).tdiv d = k at c
    have c' : ((0 : ℝ) ≤ d * k ∧ (d * k : ℝ) ≤ g - g₀) ∨ ((g - g₀ : ℝ) ≤ d * k ∧ (d * k : ℝ) ≤ 0) := by exact_mod_cast c
    have := abs_le.1 n; have := le_abs_self ((g : ℝ) - a); have := neg_abs_le ((g : ℝ) - a)
    rcases c' with c' | c' <;> exact abs_le.2 ⟨by linarith [c'.1, c'.2], by linarith [c'.1, c'.2]⟩
  unfold rho
  refine exp_le_exp.2 ?_
  have e : (((g - g₀).tdiv d : ℤ) - (a - g₀) / d : ℝ) ^ 2 / (2 * (s / d) ^ 2) = ((g₀ : ℝ) + d * ((g - g₀).tdiv d : ℤ) - a) ^ 2 / (2 * s ^ 2) := by
    field_simp; ring
  rw [neg_div, neg_div, e, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (sq_le_sq.2 b) (by positivity)

/-- Points of a grid whose step divides q - 1 lie at distances of the step or more. -/
theorem grid_separated {d : ℕ} (hd : d ∣ q - 1) (g g' : ℤ) (h : OnGrid d g) (h' : OnGrid d g') (l : g < g') : g + d ≤ g' := by
  have val : ∀ x : ℤ, (((x : Fq).val : ℕ) : ℤ) = x % 8380417 := fun x => ZMod.val_intCast x
  obtain ⟨⟨i, hi⟩, b⟩ := h
  obtain ⟨⟨j, hj⟩, b'⟩ := h'
  obtain ⟨n, hn⟩ := hd
  have v := val g; have v' := val g'
  have qq : q - 1 = 8380416 := rfl
  have top : d * i + d ≤ 8380416 := by
    rw [hi, hn] at b
    rw [← qq, hn, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left b)
  rw [hi] at v; rw [hj] at v'
  by_cases c : g / 8380417 = g' / 8380417
  · have lt : d * i < d * j := by omega
    have : d * i + d ≤ d * j := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left lt)
    omega
  · omega

/-- The lattice bound on the normaliser. -/
theorem normaliser_le {d : ℕ} (h0 : 0 < d) (hd : d ∣ q - 1) {v : ℝ} (hv : 0 < v) (a : ℝ) :
    normaliser d v a ≤ (1 + delta (√v / d)) / d := by
  have s0 := sqrt_pos.2 hv
  have p : 0 < √(2 * π) := by positivity
  have e : normaliser d v a = (∑' g : ℤ, if OnGrid d g then rho √v (g - a) else 0) / (√v * √(2 * π)) := by
    rw [normaliser, ← tsum_div_const]
    refine tsum_congr fun g => ?_
    split_ifs
    · rw [dens, rho, sq_sqrt hv.le, mul_comm (2 * π), sqrt_mul hv.le]
    · simp
  rw [e, div_le_iff₀ (by positivity)]
  exact (separated_le h0 (grid_separated hd) s0 a).trans_eq (by ring)
theorem normaliser_nonneg (d : ℕ) (v a : ℝ) : 0 ≤ normaliser d v a :=
  tsum_nonneg fun g => by split_ifs; exacts [by unfold dens; positivity, le_rfl]

/-- A bound on the smoothing error from a bound y on exp(-2 π² s²). -/
theorem delta_le {s y : ℝ} (hs : 0 < s) (h : exp (-(2 * π ^ 2 * s ^ 2)) ≤ y) (h1 : y < 1) : delta s ≤ 2 * y / (1 - y ^ 3) := by
  have y0 : 0 ≤ y := (exp_pos _).le.trans h
  have g : HasSum (fun j : ℕ => y * (y ^ 3) ^ j) (y * (1 - y ^ 3)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (pow_lt_one₀ y0 h1 three_ne_zero)).mul_left _
  have := (summable_delta hs).tsum_le_tsum (fun j => ?_) g.summable
  · rw [g.tsum_eq] at this
    unfold delta; rw [mul_div_assoc, div_eq_mul_inv]; linarith
  · rw [← pow_mul, ← pow_succ']
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h _)
    rw [← exp_nat_mul]
    refine exp_le_exp.2 ?_
    have k : ((3 * j + 1 : ℕ) : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
      have : 3 * j + 1 ≤ (j + 1) ^ 2 := by nlinarith [Nat.le_self_pow two_ne_zero j]
      exact_mod_cast this
    have : 0 ≤ 2 * π ^ 2 * s ^ 2 := by positivity
    nlinarith
end RimeCapped.Rows
