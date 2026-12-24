import Common.Tools.ChallengeSet
/-! # Steps toward the exponential moment of |c(ζ)|²

The proof averages the signs, compares sampling without replacement with a product (`esymm_le`), and averages `cosh` over
the angles by the second moment (`cosh_le_interp`). -/

open Finset

-- This style linter unfolds the type of a membership hypothesis in `ball w` and overflows; it checks names only.
set_option linter.constructorNameAsVariable false

namespace Common.Challenge

/-! ## Step 1: averaging the signs -/

theorem support_mem_powersetCard {w : ℕ} {c : Fin 256 → ℤ} (hc : c ∈ ball w) :
    ({k | c k ≠ 0} : Finset (Fin 256)) ∈ powersetCard w (univ : Finset (Fin 256)) := by
  rw [mem_ball, weight] at hc
  rw [mem_powersetCard]
  exact ⟨subset_univ _, hc.2⟩

/-- A sum over B_w of a product over coefficients, fibred by the support. -/
theorem sum_ball_prod (w : ℕ) (g : Fin 256 → ℤ → ℝ) :
    ∑ c ∈ ball w, ∏ k, g k (c k) =
      ∑ S ∈ powersetCard w (univ : Finset (Fin 256)),
        ∏ k, (if k ∈ S then g k (-1) + g k 1 else g k 0) := by
  rw [← sum_fiberwise_of_maps_to (s := ball w) (t := powersetCard w (univ : Finset (Fin 256)))
    (g := fun c => ({k | c k ≠ 0} : Finset (Fin 256)))]
  · refine sum_congr rfl fun S hS => ?_
    have hcard : #S = w := (mem_powersetCard.1 hS).2
    have hset : ({c ∈ ball w | ({k | c k ≠ 0} : Finset (Fin 256)) = S}) =
        Fintype.piFinset fun k => if k ∈ S then ({-1, 1} : Finset ℤ) else {0} := by
      ext c
      simp only [mem_filter, mem_ball, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨hv, -⟩, hs⟩ k
        have hk : k ∈ S ↔ c k ≠ 0 := by rw [← hs]; simp
        by_cases h : k ∈ S
        · have := hk.1 h
          rcases hv k with h1 | h1 | h1 <;> simp_all
        · have : c k = 0 := by by_contra h'; exact h (hk.2 h')
          simp [h, this]
      · intro h
        have hs : ({k | c k ≠ 0} : Finset (Fin 256)) = S := by
          ext k
          have := h k
          by_cases hk : k ∈ S
          · simp only [hk, if_true, mem_insert, mem_singleton] at this
            rcases this with h1 | h1 <;> simp [h1, hk]
          · simp only [hk, if_false, mem_singleton] at this
            simp [this, hk]
        refine ⟨⟨fun k => ?_, by rw [weight, hs, hcard]⟩, hs⟩
        have := h k
        by_cases hk : k ∈ S
        · simp only [hk, if_true, mem_insert, mem_singleton] at this
          tauto
        · simp only [hk, if_false, mem_singleton] at this
          tauto
    rw [hset, ← prod_univ_sum]
    refine prod_congr rfl fun k _ => ?_
    by_cases hk : k ∈ S <;> simp [hk]
  · exact fun c => support_mem_powersetCard

/-- Summing over the signs: the sum of `exp ⟨c, t⟩` over the ball is `2^w` times the sum over supports `S` of `∏_{k ∈ S} cosh (t k)`. -/
theorem sum_ball_exp (w : ℕ) (t : Fin 256 → ℝ) :
    ∑ c ∈ ball w, Real.exp (∑ k, (c k : ℝ) * t k) =
      2 ^ w * ∑ S ∈ powersetCard w (univ : Finset (Fin 256)), ∏ k ∈ S, Real.cosh (t k) := by
  simp_rw [Real.exp_sum]
  rw [sum_ball_prod w fun k j => Real.exp ((j : ℝ) * t k), mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hcard : #S = w := (mem_powersetCard.1 hS).2
  have : ∀ k, (if k ∈ S then Real.exp (((-1 : ℤ) : ℝ) * t k) + Real.exp (((1 : ℤ) : ℝ) * t k)
      else Real.exp (((0 : ℤ) : ℝ) * t k)) = if k ∈ S then 2 * Real.cosh (t k) else 1 := by
    intro k
    by_cases hk : k ∈ S
    · simp only [hk, if_true, Real.cosh_eq]
      push_cast
      rw [one_mul, neg_one_mul]
      ring
    · simp [hk]
  simp_rw [this]
  rw [Fintype.prod_ite_mem, prod_mul_distrib, prod_const, hcard]

/-- |B_w| = C(256, w) 2^w. -/
theorem card_ball (w : ℕ) : (ball w).card = Nat.choose 256 w * 2 ^ w := by
  have h := sum_ball_exp w fun _ => 0
  simp only [mul_zero, sum_const_zero, Real.exp_zero, sum_const, nsmul_eq_mul, mul_one,
    Real.cosh_zero, prod_const_one, card_powersetCard, card_univ, Fintype.card_fin] at h
  rw [mul_comm] at h
  exact_mod_cast h

theorem ball_nonempty {w : ℕ} (hw : w ≤ 256) : (ball w).Nonempty := by
  rw [← card_pos, card_ball]
  exact Nat.mul_pos (Nat.choose_pos hw) (by positivity)

/-! ## Step 2: sampling without replacement -/

theorem tangent_pow (μ m : ℝ) (hμ : 0 ≤ μ) (hm : 0 ≤ m) (k : ℕ) :
    μ ^ (k + 1) + (k + 1) * μ ^ k * (m - μ) ≤ m ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : m * (μ ^ (k + 1) + (k + 1) * μ ^ k * (m - μ)) ≤ m * m ^ (k + 1) :=
      mul_le_mul_of_nonneg_left ih hm
    have h2 : 0 ≤ ((k : ℝ) + 1) * μ ^ k * (m - μ) ^ 2 := by positivity
    have h3 : μ ^ (k + 1 + 1) + ((k + 1 : ℕ) + 1) * μ ^ (k + 1) * (m - μ) +
        ((k : ℝ) + 1) * μ ^ k * (m - μ) ^ 2 = m * (μ ^ (k + 1) + (k + 1) * μ ^ k * (m - μ)) := by
      push_cast; ring
    have h4 : m ^ (k + 1 + 1) = m * m ^ (k + 1) := by ring
    linarith

/-- The product form of Hoeffding's comparison ("E_S <= (avg_i cosh(...))^tau"): the k-th elementary
symmetric sum of nonnegative numbers with mean at most m is at most C(n,k) m^k. -/
theorem esymm_le {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (s : Finset ι) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∀ (k : ℕ) (m : ℝ), 0 ≤ m → ∑ i ∈ s, a i ≤ #s * m →
      ∑ S ∈ powersetCard k s, ∏ i ∈ S, a i ≤ Nat.choose #s k * m ^ k := by
  induction s using Finset.induction_on with
  | empty =>
    intro k m _ _
    cases k with
    | zero => simp
    | succ k => rw [powersetCard_eq_empty.2 (by simp)]; simp
  | insert x s hx ih =>
    intro k m hm hsum
    cases k with
    | zero => simp
    | succ k =>
      have ha' : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (mem_insert_of_mem hi)
      have hax : 0 ≤ a x := ha x (mem_insert_self _ _)
      have hs0 : 0 ≤ ∑ i ∈ s, a i := sum_nonneg ha'
      obtain ⟨μ, hμ0, hsμ⟩ : ∃ μ : ℝ, 0 ≤ μ ∧ ∑ i ∈ s, a i = #s * μ := by
        refine ⟨(∑ i ∈ s, a i) / #s, by positivity, ?_⟩
        rcases s.eq_empty_or_nonempty with h | h
        · simp [h]
        · have : (#s : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 h).ne'
          field_simp
      have h1 := ih ha' (k + 1) μ hμ0 hsμ.le
      have h2 := ih ha' k μ hμ0 hsμ.le
      have hdisj : Disjoint (powersetCard (k + 1) s) ((powersetCard k s).image (insert x)) := by
        rw [disjoint_left]
        intro S hS hS'
        obtain ⟨T, -, rfl⟩ := mem_image.1 hS'
        exact hx ((mem_powersetCard.1 hS).1 (mem_insert_self _ _))
      have hnot : ∀ T ∈ powersetCard k s, x ∉ T := fun T hT h => hx ((mem_powersetCard.1 hT).1 h)
      have hinj : Set.InjOn (insert x : Finset ι → Finset ι) (powersetCard k s : Set (Finset ι)) := by
        intro T hT U hU h
        rw [← erase_insert (hnot T hT), h, erase_insert (hnot U hU)]
      have hsplit : ∑ S ∈ powersetCard (k + 1) (insert x s), ∏ i ∈ S, a i =
          ∑ S ∈ powersetCard (k + 1) s, ∏ i ∈ S, a i + a x * ∑ S ∈ powersetCard k s, ∏ i ∈ S, a i := by
        rw [powersetCard_succ_insert hx, sum_union hdisj, sum_image hinj, mul_sum]
        congr 1
        exact sum_congr rfl fun T hT => prod_insert (hnot T hT)
      rw [hsplit, card_insert_of_notMem hx]
      rw [sum_insert hx, card_insert_of_notMem hx, hsμ] at hsum
      have hc1 : ((Nat.choose (#s + 1) (k + 1) : ℕ) : ℝ) = Nat.choose #s k + Nat.choose #s (k + 1) := by
        rw [Nat.choose_succ_succ']; push_cast; ring
      have hc2 : ((#s : ℝ) + 1) * Nat.choose #s k = Nat.choose (#s + 1) (k + 1) * ((k : ℝ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq #s k
      have ht := tangent_pow μ m hμ0 hm k
      have hC : (0 : ℝ) ≤ Nat.choose (#s + 1) (k + 1) := by positivity
      have hD : (0 : ℝ) ≤ Nat.choose #s k * μ ^ k := by positivity
      have h3 := mul_le_mul_of_nonneg_left ht hC
      have h4 := mul_le_mul_of_nonneg_left h2 hax
      have h5 : a x - μ ≤ ((#s : ℝ) + 1) * (m - μ) := by
        rw [Nat.cast_add_one] at hsum; linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hD
      have h7 : (Nat.choose (#s + 1) (k + 1) : ℝ) * (μ ^ (k + 1) + (k + 1) * μ ^ k * (m - μ)) =
          (Nat.choose #s k + Nat.choose #s (k + 1)) * μ ^ (k + 1) +
            Nat.choose #s k * μ ^ k * (((#s : ℝ) + 1) * (m - μ)) := by
        have : (Nat.choose #s k : ℝ) * μ ^ k * (((#s : ℝ) + 1) * (m - μ)) =
            (((#s : ℝ) + 1) * Nat.choose #s k) * μ ^ k * (m - μ) := by ring
        rw [this, hc2, ← hc1]; ring
      have h8 : (Nat.choose #s k : ℝ) * μ ^ k * (a x - μ) =
          a x * (Nat.choose #s k * μ ^ k) - Nat.choose #s k * μ ^ (k + 1) := by ring
      nlinarith

/-! ## Step 3: the average of cosh over the angles -/

/-- cosh √u is convex in u: for t² = l R² with l in [0,1], cosh t ≤ (1-l) + l cosh R. -/
theorem cosh_le_interp (t R l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (h : t ^ 2 = l * R ^ 2) :
    Real.cosh t ≤ (1 - l) + l * Real.cosh R := by
  refine hasSum_le ?_ (Real.hasSum_cosh t)
    ((hasSum_ite_eq 0 (1 - l)).add ((Real.hasSum_cosh R).mul_left l))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : l ^ n ≤ l := pow_le_of_le_one hl0 hl1 hn.ne'
    have h2 : t ^ (2 * n) = l ^ n * R ^ (2 * n) := by rw [pow_mul, h, mul_pow, ← pow_mul]
    have h3 : 0 ≤ R ^ (2 * n) := by rw [pow_mul]; positivity
    rw [if_neg hn.ne', zero_add, h2, ← mul_div_assoc]
    gcongr

theorem norm_root {ζ : ℂ} (hζ : ζ ^ 256 = -1) : ‖ζ‖ = 1 := by
  have : ‖ζ‖ ^ 256 = 1 := by rw [← norm_pow, hζ]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this

theorem sum_sq_root {ζ : ℂ} (hζ : ζ ^ 256 = -1) : ∑ k : Fin 256, (ζ ^ (k : ℕ)) ^ 2 = 0 := by
  have h1 : ζ ^ 2 ≠ 1 := by
    intro h
    have : ζ ^ 256 = 1 := by rw [show (256 : ℕ) = 2 * 128 from rfl, pow_mul, h, one_pow]
    rw [hζ] at this
    norm_num at this
  have h2 : (ζ ^ 2) ^ 256 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ]; norm_num
  have h3 : ∀ k : ℕ, (ζ ^ k) ^ 2 = (ζ ^ 2) ^ k := fun k => by rw [← pow_mul, ← pow_mul, mul_comm]
  simp_rw [h3]
  rw [Fin.sum_univ_eq_sum_range (fun k => (ζ ^ 2) ^ k) 256, geom_sum_eq h1, h2]
  simp

theorem re_sq_add_im_sq_root {ζ : ℂ} (hζ : ζ ^ 256 = -1) (k : ℕ) :
    (ζ ^ k).re ^ 2 + (ζ ^ k).im ^ 2 = 1 := by
  have : ‖ζ ^ k‖ ^ 2 = 1 := by rw [norm_pow, norm_root hζ]; simp
  rw [Complex.sq_norm, Complex.normSq_apply] at this
  linarith

/-- The second moment of a direction over the 256 lines: avg cos² = 1/2. -/
theorem second_moment {ζ : ℂ} (hζ : ζ ^ 256 = -1) (g1 g2 : ℝ) :
    ∑ k : Fin 256, (g1 * (ζ ^ (k : ℕ)).re + g2 * (ζ ^ (k : ℕ)).im) ^ 2 = 128 * (g1 ^ 2 + g2 ^ 2) := by
  have h := sum_sq_root hζ
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [Complex.re_sum] at hre
  rw [Complex.im_sum] at him
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hre him
  have : ∀ k : Fin 256, (g1 * (ζ ^ (k : ℕ)).re + g2 * (ζ ^ (k : ℕ)).im) ^ 2 =
      (g1 ^ 2 + g2 ^ 2) / 2 +
        (g1 ^ 2 - g2 ^ 2) / 2 * ((ζ ^ (k : ℕ)).re * (ζ ^ (k : ℕ)).re - (ζ ^ (k : ℕ)).im * (ζ ^ (k : ℕ)).im) +
        g1 * g2 * ((ζ ^ (k : ℕ)).re * (ζ ^ (k : ℕ)).im + (ζ ^ (k : ℕ)).im * (ζ ^ (k : ℕ)).re) := by
    intro k
    have := re_sq_add_im_sq_root hζ k
    linear_combination ((g1 ^ 2 + g2 ^ 2) / 2) * this
  simp_rw [this]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hre, him]
  simp
  ring

/-- The mean of `cosh` over the 256 powers of `ζ` is at most `exp (r² / 4)`, where `r² = g1² + g2²`. -/
theorem sum_cosh_le {ζ : ℂ} (hζ : ζ ^ 256 = -1) (g1 g2 : ℝ) :
    ∑ k : Fin 256, Real.cosh (g1 * (ζ ^ (k : ℕ)).re + g2 * (ζ ^ (k : ℕ)).im) ≤
      256 * Real.exp ((g1 ^ 2 + g2 ^ 2) / 4) := by
  set R : ℝ := √(g1 ^ 2 + g2 ^ 2) with hR
  have hR2 : R ^ 2 = g1 ^ 2 + g2 ^ 2 := Real.sq_sqrt (by positivity)
  have hle : ∀ k : Fin 256, (g1 * (ζ ^ (k : ℕ)).re + g2 * (ζ ^ (k : ℕ)).im) ^ 2 ≤ R ^ 2 := by
    intro k
    have := re_sq_add_im_sq_root hζ k
    rw [hR2]
    nlinarith [sq_nonneg (g1 * (ζ ^ (k : ℕ)).im - g2 * (ζ ^ (k : ℕ)).re)]
  rcases eq_or_lt_of_le (sq_nonneg R) with h0 | h0
  · have hz : ∀ k : Fin 256, g1 * (ζ ^ (k : ℕ)).re + g2 * (ζ ^ (k : ℕ)).im = 0 := fun k =>
      pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (h0 ▸ hle k) (sq_nonneg _))
    simp_rw [hz]
    rw [← hR2, ← h0]
    simp
  · have hk : ∀ k : Fin 256, Real.cosh (g1 * (ζ ^ (k : ℕ)).re + g2 * (ζ ^ (k : ℕ)).im) ≤
        1 + (g1 * (ζ ^ (k : ℕ)).re + g2 * (ζ ^ (k : ℕ)).im) ^ 2 * ((Real.cosh R - 1) / R ^ 2) := by
      intro k
      have := cosh_le_interp (g1 * (ζ ^ (k : ℕ)).re + g2 * (ζ ^ (k : ℕ)).im) R
        ((g1 * (ζ ^ (k : ℕ)).re + g2 * (ζ ^ (k : ℕ)).im) ^ 2 / R ^ 2)
        (by positivity) ((div_le_one h0).2 (hle k)) (div_mul_cancel₀ _ h0.ne').symm
      refine this.trans (le_of_eq ?_)
      ring
    refine (sum_le_sum fun k _ => hk k).trans ?_
    rw [sum_add_distrib, ← sum_mul, second_moment hζ, ← hR2]
    have h1 : Real.cosh R = 2 * Real.cosh (R / 2) ^ 2 - 1 := by
      have a := Real.cosh_two_mul (R / 2)
      have b := Real.cosh_sq (R / 2)
      rw [show 2 * (R / 2) = R by ring] at a
      linarith
    have h2 : Real.cosh (R / 2) ^ 2 ≤ Real.exp (R ^ 2 / 4) := by
      have a := Real.cosh_le_exp_half_sq (R / 2)
      have b : Real.exp (R ^ 2 / 4) = Real.exp ((R / 2) ^ 2 / 2) ^ 2 := by
        rw [sq (Real.exp _), ← Real.exp_add]; congr 1; ring
      rw [b]
      exact pow_le_pow_left₀ (Real.cosh_pos _).le a 2
    have h3 : 128 * R ^ 2 * ((Real.cosh R - 1) / R ^ 2) = 128 * (Real.cosh R - 1) := by
      have hR0 : R ≠ 0 := fun h => by simp [h] at h0
      field_simp
    rw [h3]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith

end Common.Challenge
