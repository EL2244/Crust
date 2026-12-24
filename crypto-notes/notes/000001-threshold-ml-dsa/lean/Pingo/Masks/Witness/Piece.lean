import Pingo.Masks.Main
/-! # Pingo, integer masks: controls on a piece

The range of a piece is reached. Against the masses of a piece themselves the moment is infinite, so the majorant is
needed, and it serves no shift beyond `2^-39 W`. With one uniform value in place of two the cost is of order `D/W` against
every distribution, so the bound of Lemma 3 fails. -/
noncomputable section
namespace Pingo.Masks.Witness
open Common Finset Function Classical Proof
open scoped ENNReal

theorem read_ones (k o : ℕ) : read k (fun _ => true) o = 17 * 2 ^ k - 1 := by
  have (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℤ) ^ i = 2 ^ n - 1 := by exact_mod_cast geom_two n
  simp only [read, ones, number, Bool.toNat_true, one_mul, sum_const, card_range, smul_eq_mul, Nat.cast_sum, Nat.cast_pow,
    Nat.cast_ofNat, this, mul_one]
  ring

/-- The bound on a piece is reached by a stream of ones. -/
theorem range_reached (k : ℕ) : ∃ st, read k st 0 = 17 * 2 ^ k - 1 := ⟨_, read_ones k 0⟩

theorem top_of_out {k : ℕ} {D : ℤ} {a : ℝ} (ha : 1 < a) (hD : D ≠ 0) {q : PMF ℤ}
    (hq : ∀ s, 17 * 2 ^ k - 1 + |D| ≤ |s| → q s = 0) : renyi a (shift D (piece k)) q = ⊤ := by
  by_contra h
  have W0 : (0 : ℤ) < 2 ^ k := by positivity
  have key (r : ℤ) (h1 : |r| < 17 * 2 ^ k) (h2 : 17 * 2 ^ k - 1 + |D| ≤ |r + D|) : False := by
    refine support_subset_of_renyi ha h (show r + D ∈ _ from ?_) (hq _ h2)
    rw [PMF.mem_support_iff, shift_apply, add_sub_cancel_right, piece_eq]
    simpa using pr_pos h1
  rcases lt_or_gt_of_ne hD with c | c
  · exact key (-(17 * 2 ^ k - 1)) (abs_lt.2 ⟨by omega, by omega⟩) (by rw [abs_of_neg c, abs_of_neg (by omega)]; omega)
  · exact key (17 * 2 ^ k - 1) (abs_lt.2 ⟨by omega, by omega⟩) (by rw [abs_of_pos c, abs_of_pos (by omega)])

/-- Control: against the masses of a piece themselves, each shift other than zero has an infinite moment. -/
theorem against_itself (k : ℕ) (D : ℤ) (a : ℝ) (ha : 1 < a) (hD : D ≠ 0) : renyi a (shift D (piece k)) (piece k) = ⊤ :=
  top_of_out ha hD fun _ hs => piece_out (by have := abs_pos.2 hD; omega)

/-- Control: each shift beyond `2^-39 W` has an infinite moment against the majorant, so the range of Lemma 3 is sharp. -/
theorem beyond_range (k : ℕ) (D : ℤ) (a : ℝ) (hk : 43 ≤ k) (ha : 1 < a) (hD : ¬ Near k D) :
    renyi a (shift D (piece k)) (bar k) = ⊤ := by
  obtain ⟨d, hd, -⟩ := steps hk
  rw [near_iff hd, not_le] at hD
  refine top_of_out ha (by rintro rfl; simp at hD; omega) fun s hs => ?_
  rw [bar_apply hd, weight, if_neg fun i => by have := inside_lt i; omega, ENNReal.div_eq_zero_iff, ENNReal.iSup_eq_zero]
  refine .inl fun D' => piece_out ?_
  have h1 := (near_iff hd).1 D'.2
  have h2 : |s| ≤ |s - D'| + |D'.1| := by simpa using abs_add_le (s - D') D'
  omega

/-! ## One uniform value -/

/-- A piece with one uniform value in place of two. -/
def flat (k : ℕ) : PMF ℤ := (fun st => 2 ^ k * (ones st 0 32 - 17) + number st 32 k) <$> fair (32 + k)

theorem flat_cell (k c x D : ℕ) (hc : c ≤ 32) (h : x + D ≤ 2 ^ k) :
    mean (flat k) (fun s => ind (2 ^ k * (c - 17) + x ≤ s ∧ s < 2 ^ k * (c - 17) + x + D)) = .ofReal (binom c * D / 2 ^ k) := by
  have e (s t : Stream) : (2 ^ k * (ones (join 32 s t) 0 32 - 17) + number (join 32 s t) 32 k : ℤ) =
      2 ^ k * (ones s 0 32 - 17) + number t 0 k := by
    rw [ones_congr (t := s) (o' := 0) fun i hi => if_pos (by omega),
      number_congr (t := t) (o' := 0) fun i _ => by rw [join, if_neg (by omega), Nat.add_sub_cancel_left, zero_add]]
  let g (β u : ℕ) := ind ((2 ^ k * (c - 17) + x : ℤ) ≤ 2 ^ k * (β - 17) + u ∧ (2 ^ k * (β - 17) + u : ℤ) < 2 ^ k * (c - 17) + x + D)
  have hz : (x : ℤ) + D ≤ 2 ^ k := by exact_mod_cast h
  have W0 : (0 : ℤ) ≤ 2 ^ k := by positivity
  rw [flat, mean_map', mean_fair_add]
  simp only [e]
  refine ((congrArg _ (funext fun s => mean_number k (g (ones s 0 32)))).trans
    (mean_ones 32 fun β => 2⁻¹ ^ k * ∑ u ∈ Finset.range (2 ^ k), g β u)).trans ?_
  rw [sum_eq_single c (fun β _ hβ => ?_) fun h => absurd (mem_range.2 (by omega)) h]
  · have : ∑ u ∈ Finset.range (2 ^ k), g c u = D := by
      rw [← sum_subset (s₁ := Ico x (x + D)) (fun u hu => mem_range.2 (by have := mem_Ico.1 hu; omega))
        fun u _ hu => ind_neg (by rw [mem_Ico] at hu; omega),
        sum_congr rfl fun u hu => ind_pos (by rw [mem_Ico] at hu; omega)]
      simp
    rw [this, binom, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, inv_pow]
    field_simp
  · rw [sum_eq_zero fun u hu => ind_neg ?_, mul_zero, mul_zero]
    have hu' : (u : ℤ) < 2 ^ k := by exact_mod_cast mem_range.1 hu
    rcases lt_or_gt_of_ne hβ with l | l
    · have := mul_le_mul_of_nonneg_left (show (β : ℤ) + 1 ≤ c by omega) W0
      intro ⟨_, _⟩; linarith
    · have := mul_le_mul_of_nonneg_left (show (c : ℤ) + 1 ≤ β by omega) W0
      intro ⟨_, _⟩; linarith

theorem two_mul_le (p q : ℝ≥0∞) (hp : p ≠ ⊤) (hq : q ≠ ⊤) {h : ℝ} (h0 : 0 ≤ h) :
    p * .ofReal (2 * h) ≤ p ^ (2 : ℝ) / q ^ ((2 : ℝ) - 1) + q * .ofReal (h ^ 2) := by
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two]
  by_cases z : q = 0
  · by_cases z' : p = 0
    · simp [z']
    · simp [z, ENNReal.div_zero (pow_ne_zero 2 z')]
  lift p to NNReal using hp
  lift q to NNReal using hq
  have q0 : (0 : ℝ) < q := by exact_mod_cast pos_iff_ne_zero.2 (by simpa using z)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := q), ← ENNReal.ofReal_pow p.coe_nonneg,
    ← ENNReal.ofReal_div_of_pos q0, ← ENNReal.ofReal_mul p.coe_nonneg, ← ENNReal.ofReal_mul q0.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_add' _ _ _ q0.ne', le_div_iff₀ q0]
  nlinarith [sq_nonneg ((p : ℝ) - q * h)]

theorem test_le (p q : PMF ℤ) (E : ℤ → Prop) {x u : ℝ} (hx : mean p (fun s => ind (E s)) = .ofReal x) (x0 : 0 ≤ x)
    (u0 : 0 ≤ u) : .ofReal (2 + 2 * (u - 1) * x) ≤ renyi 2 p q + mean q fun s => .ofReal ((if E s then u else 1) ^ 2) := by
  have x1 : x ≤ 1 := ENNReal.ofReal_le_one.1 (hx ▸ mean_ind_le_one ..)
  have hn : mean p (fun s => ind (¬ E s)) = .ofReal (1 - x) := by
    rw [ENNReal.ofReal_sub _ x0, ENNReal.ofReal_one, ← mean_ind_add_not p E, hx, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  calc _ = mean p fun s => .ofReal (2 * u) * ind (E s) + .ofReal 2 * ind (¬ E s) := by
        rw [mean_add, mean_mul, mean_mul, hx, hn, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul two_pos.le,
          ← ENNReal.ofReal_add (by positivity) (by linarith)]
        congr 1; ring
    _ ≤ _ := by
        rw [renyi, mean, mean, ← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun s => le_trans (le_of_eq ?_)
          (two_mul_le _ _ (p.apply_ne_top s) (q.apply_ne_top s) (h := if E s then u else 1) (by split_ifs <;> linarith))
        by_cases h : E s <;> simp [ind, h]

/-- Control: with one uniform value, no distribution `q` serves both no shift and the shift `D` at a cost below `D/(400 W)` in
the moment of order 2. Two uniform values cost about `D²/(4 W²)`. -/
theorem one_uniform (k D : ℕ) (hD : D ≤ 2 ^ k) (q : PMF ℤ) :
    .ofReal (2 + D / (200 * 2 ^ k)) ≤ renyi 2 (flat k) q + renyi 2 (shift D (flat k)) q := by
  let E (s : ℤ) := 2 ^ k * ((13 : ℕ) - 17) + (0 : ℕ) ≤ s ∧ s < 2 ^ k * ((13 : ℕ) - 17) + (0 : ℕ) + D
  have h0 := flat_cell k 13 0 D (by norm_num) (by omega)
  have h1 : mean (shift D (flat k)) (fun s => ind (E s)) = .ofReal (binom 12 * D / 2 ^ k) := by
    rw [← flat_cell k 12 (2 ^ k - D) D (by norm_num) (by omega), shift, mean_map']
    refine congrArg _ (funext fun s => ind_congr ?_)
    simp only [E]; push_cast [hD]; omega
  have b12 : binom 12 = 225792840 / 2 ^ 32 := by rw [← mass_eq, show mass 12 = 225792840 / 2 ^ 32 by decide +kernel]; norm_num
  have b13 : binom 13 = 347373600 / 2 ^ 32 := by rw [← mass_eq, show mass 13 = 347373600 / 2 ^ 32 by decide +kernel]; norm_num
  have t0 := test_le _ q E (u := 1.185) h0 (by rw [b13]; positivity) (by norm_num)
  have t1 := test_le _ q E (u := 0.771) h1 (by rw [b12]; positivity) (by norm_num)
  have y0 : (0 : ℝ) ≤ D / 2 ^ k := by positivity
  have y1 : (D / 2 ^ k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hD
  have t := add_le_add t0 t1
  rw [add_add_add_comm, b12, b13, mul_div_assoc, mul_div_assoc,
    ← ENNReal.ofReal_add (by linarith) (by linarith)] at t
  refine (ENNReal.add_le_add_iff_right (a := .ofReal 2) ENNReal.ofReal_ne_top).1 (le_trans ?_ (t.trans (add_le_add le_rfl ?_)))
  · rw [← ENNReal.ofReal_add (by positivity) two_pos.le, mul_comm (200 : ℝ), ← div_div]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [← mean_add]
    refine mean_le _ fun s _ => ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by split_ifs <;> norm_num)

/-- Control: with one uniform value, the bound of Lemma 3 fails at the order 2 against every distribution. -/
theorem one_uniform_fails (k : ℕ) (hk : 43 ≤ k) (q : PMF ℤ) : ¬ ∀ D : ℤ, Near k D →
    renyi 2 (shift D (flat k)) q ≤ .ofReal (Real.exp (2 * 2 ^ (-86.9 : ℝ) + 0.51 * 2 ^ 2 * J * D ^ 2 / 4 ^ k)) := by
  intro h
  obtain ⟨d, hd, d2⟩ := steps hk
  have wr : (2 : ℝ) ^ k = 2 ^ 39 * d := by exact_mod_cast hd
  have d0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h0 := h 0 (by simp [Near])
  have h1 := h d ((near_iff hd).2 (by simp))
  rw [show shift 0 (flat k) = flat k from PMF.ext fun s => by rw [shift_apply, sub_zero]] at h0
  have t := (one_uniform k d (by omega) q).trans (add_le_add h0 h1)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff (by positivity),
    four_pow, wr, show (d : ℝ) / (200 * (2 ^ 39 * d)) = 1 / (200 * 2 ^ 39) by field_simp,
    show 0.51 * 2 ^ 2 * J * ((d : ℤ) : ℝ) ^ 2 / (2 ^ 39 * d * (2 ^ 39 * d)) = 2.04 * J / 2 ^ 78 by
      push_cast; field_simp; ring] at t
  have e0 : (0 : ℝ) < 2 ^ (-86.9 : ℝ) := by positivity
  have e1 : (2 : ℝ) ^ (-86.9 : ℝ) ≤ 1 / 2 ^ 86 := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have j0 := jValue.1
  have j1 := jValue.2
  have b {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
    have := (abs_le.1 (Real.abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg x0]))).2
    rw [abs_of_nonneg x0] at this; linarith
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, add_zero] at t
  linarith [b (x := 2 * 2 ^ (-86.9 : ℝ)) (by linarith) (by linarith),
    b (x := 2 * 2 ^ (-86.9 : ℝ) + 2.04 * J / 2 ^ 78) (by linarith) (by linarith)]

end Pingo.Masks.Witness
