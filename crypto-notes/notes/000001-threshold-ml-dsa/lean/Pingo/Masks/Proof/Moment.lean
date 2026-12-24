import Pingo.Masks.Proof.Quad
import Common.Tools.Renyi
/-! # The majorant and Lemma 3 -/
noncomputable section
namespace Pingo.Masks.Proof
open Common Finset Function Classical
open scoped ENNReal
variable {k d : ℕ} {a : ℝ} {D : ℤ}

theorem near_iff (hd : 2 ^ k = 2 ^ 39 * d) : Near k D ↔ |D| ≤ d := by
  have wz : (2 : ℤ) ^ k = 2 ^ 39 * d := by exact_mod_cast hd
  unfold Near; omega

theorem steps (h : 43 ≤ k) : ∃ d, 2 ^ k = 2 ^ 39 * d ∧ 2 ≤ d :=
  ⟨2 ^ (k - 39), by rw [← pow_add]; congr 1; omega,
    (pow_one 2).ge.trans (Nat.pow_le_pow_right two_pos (by omega))⟩

theorem shift_le_weight {s : ℤ} (h : ¬ Inside k s) (hD : Near k D) : piece k (s - D) ≤ weight k s := by
  rw [weight, if_neg h]
  exact le_iSup (fun D' : {D' // Near k D'} => piece k (s - D')) ⟨D, hD⟩

theorem piece_le_weight (k : ℕ) (s : ℤ) : piece k s ≤ weight k s := by
  by_cases h : Inside k s
  · rw [weight, if_pos h]
  · simpa using shift_le_weight (D := 0) h (by simp [Near])

/-- The weights near the ends. -/
def edge (k : ℕ) : ℝ≥0∞ := ∑' s, if Inside k s then 0 else weight k s

theorem weight_edge (hd : 2 ^ k = 2 ^ 39 * d) {s : ℤ} (h : ¬ Inside k s) :
    weight k s ≤ .ofReal (max 0 (17 * 2 ^ k + d - |s| : ℝ) / (2 ^ 32 * 4 ^ k)) := by
  have wz : (2 : ℤ) ^ k = 2 ^ 39 * d := by exact_mod_cast hd
  rw [weight, if_neg h]
  refine iSup_le fun D' => ?_
  have h1 := (near_iff hd).1 D'.2
  have h2 : |s| ≤ |s - D'| + |D'.1| := by simpa using abs_add_le (s - D') D'
  rw [piece_eq, pr_end (by unfold Inside at h; omega)]
  have h3 : ((|s| : ℤ) : ℝ) ≤ (|s - D'| : ℤ) + d := by exact_mod_cast h2.trans (by omega)
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (max_le_max le_rfl (by linarith)) (by positivity))

theorem edge_le (hd : 2 ^ k = 2 ^ 39 * d) : edge k ≤ .ofReal (1.001 / 2 ^ 88) := by
  have wz : (2 : ℤ) ^ k = 2 ^ 39 * d := by exact_mod_cast hd
  have wr : (2 : ℝ) ^ k = 2 ^ 39 * d := by exact_mod_cast hd
  have d0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mul_pos_left (hd ▸ Nat.two_pow_pos k)
  let e : ℕ → ℤ := fun z => 17 * 2 ^ k + d - z
  let F : ℤ → ℝ≥0∞ := fun s => .ofReal (max 0 (17 * 2 ^ k + d - |s| : ℝ) / (2 ^ 32 * 4 ^ k))
  let A := (range (2049 * d)).image e ∪ (range (2049 * d)).image fun z => -e z
  have hF (z : ℕ) (hz : z ∈ range (2049 * d)) : F (e z) = .ofReal (z / (2 ^ 32 * 4 ^ k)) := by
    have : (0 : ℤ) ≤ e z := by have := mem_range.1 hz; simp only [e]; omega
    have h : ((|e z| : ℤ) : ℝ) = 17 * 2 ^ k + d - z := by rw [abs_of_nonneg this]; simp [e]
    simp only [F, h, sub_sub_cancel, max_eq_right (z.cast_nonneg (α := ℝ))]
  have hN (s) : F (-s) = F s := by simp [F]
  have hS : ∑ z ∈ range (2049 * d), ENNReal.ofReal (z / (2 ^ 32 * 4 ^ k)) ≤ .ofReal (1.001 / 2 ^ 88 / 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => by positivity, ← sum_div]
    refine ENNReal.ofReal_le_ofReal ?_
    have g := congrArg (Nat.cast (R := ℝ)) (sum_range_id_mul_two (2049 * d))
    have g2 : ((2049 * d - 1 : ℕ) : ℝ) ≤ 2049 * d := by exact_mod_cast Nat.sub_le _ _
    push_cast at g
    rw [div_le_iff₀ (by positivity), four_pow, wr]
    nlinarith [mul_le_mul_of_nonneg_left g2 d0.le, mul_pos d0 d0]
  calc edge k ≤ ∑' s, if s ∈ A then F s else 0 := ENNReal.tsum_le_tsum fun s => by
        split_ifs with h h' h'
        · exact zero_le
        · rfl
        · exact weight_edge hd h
        · refine (weight_edge hd h).trans (le_of_eq ?_)
          have : 17 * 2 ^ k + d ≤ |s| := by
            by_contra c
            refine h' (mem_union.2 ?_)
            unfold Inside at h
            rcases abs_choice s with r | r
            · exact .inl (mem_image.2 ⟨(17 * 2 ^ k + d - |s|).toNat, mem_range.2 (by omega), by simp only [e]; omega⟩)
            · exact .inr (mem_image.2 ⟨(17 * 2 ^ k + d - |s|).toNat, mem_range.2 (by omega), by simp only [e]; omega⟩)
          rw [max_eq_left (by rw [sub_nonpos]; exact_mod_cast this), zero_div, ENNReal.ofReal_zero]
    _ = ∑ s ∈ A, F s := by rw [tsum_eq_sum (s := A) fun s hs => if_neg hs, sum_congr rfl fun s hs => if_pos hs]
    _ ≤ ∑ s ∈ (range (2049 * d)).image e, F s + ∑ s ∈ (range (2049 * d)).image fun z => -e z, F s := by
        rw [← sum_union_inter]; exact le_self_add
    _ ≤ .ofReal (1.001 / 2 ^ 88 / 2) + .ofReal (1.001 / 2 ^ 88 / 2) := by
        refine add_le_add ?_ ?_ <;> refine (sum_image_le_of_nonneg fun _ _ => zero_le).trans ?_
        · exact (sum_congr rfl hF).trans_le hS
        · exact (sum_congr rfl fun z hz => (hN _).trans (hF z hz)).trans_le hS
    _ = _ := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), add_halves]

theorem one_le_total (k : ℕ) : 1 ≤ tsum (weight k) := (piece k).tsum_coe ▸ ENNReal.tsum_le_tsum (piece_le_weight k)

theorem total_le (hd : 2 ^ k = 2 ^ 39 * d) : tsum (weight k) ≤ .ofReal (1 + 1.001 / 2 ^ 88) := by
  rw [ENNReal.ofReal_add zero_le_one (by norm_num), ENNReal.ofReal_one, ← (piece k).tsum_coe]
  refine le_trans ?_ (add_le_add le_rfl (edge_le hd))
  rw [edge, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun s => ?_
  split_ifs with h
  · rw [weight, if_pos h, add_zero]
  · exact le_add_self

theorem bar_apply (hd : 2 ^ k = 2 ^ 39 * d) (s : ℤ) : bar k s = weight k s / tsum (weight k) := by
  rw [bar, dif_pos ⟨(zero_lt_one.trans_le (one_le_total k)).ne', ne_top_of_le_ne_top ENNReal.ofReal_ne_top (total_le hd)⟩,
    PMF.normalize_apply, div_eq_mul_inv]

theorem edge_num : (1.001 / 2 ^ 88 : ℝ) ≤ 2 ^ (-87.99 : ℝ) := by
  have : (1.001 : ℝ) ≤ 2 ^ (0.01 : ℝ) := by
    rw [Real.rpow_def_of_pos two_pos]
    linarith [Real.add_one_le_exp (Real.log 2 * 0.01), Real.log_two_gt_d9]
  rw [show (-87.99 : ℝ) = 0.01 - (88 : ℕ) by norm_num, Real.rpow_sub two_pos, Real.rpow_natCast]
  gcongr

theorem majorant : Majorant := fun k hk => by
  obtain ⟨d, hd, -⟩ := steps hk
  exact ⟨one_le_total k, (total_le hd).trans (ENNReal.ofReal_le_ofReal (by linarith [edge_num])), bar_apply hd⟩

theorem mixture : Mixture := by
  intro k s hk
  obtain ⟨d, hd, -⟩ := steps hk
  have wz : (2 : ℤ) ^ k = 2 ^ 39 * d := by exact_mod_cast hd
  have wr : (2 : ℝ) ^ k / 2 ^ 39 = d := by rw [div_eq_iff (by positivity), mul_comm]; exact_mod_cast hd
  split_ifs with h
  · rw [weight, if_pos h, ENNReal.ofReal_zero, add_zero]
  have a : 16 * 2 ^ k + d ≤ |s| := by unfold Inside at h; omega
  have lo : .ofReal (max 0 (17 * 2 ^ k + d - |s| : ℝ) / (2 ^ 32 * 4 ^ k)) ≤ weight k s := by
    obtain ⟨D, h1, h2⟩ : ∃ D : ℤ, |D| ≤ d ∧ |s - D| = |s| - d := by
      rcases abs_cases s with c | c
      · exact ⟨d, by simp, by rw [abs_of_nonneg (by omega)]; omega⟩
      · exact ⟨-d, by simp, by rw [abs_of_nonpos (by omega)]; omega⟩
    refine le_trans (le_of_eq ?_) (shift_le_weight h ((near_iff hd).2 h1))
    rw [piece_eq, pr_end (by omega), h2]
    congr 3; push_cast; ring
  rw [le_antisymm (weight_edge hd h) lo, piece_eq, pr_end (by omega), wr, Int.cast_abs,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
  congr 2
  have : (0 : ℝ) ≤ d := d.cast_nonneg
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem shift_apply (D : ℤ) (p : PMF ℤ) (s : ℤ) : shift D p s = p (s - D) := by
  rw [← mean_ind_eq, ← mean_ind_eq, shift, mean_map']
  exact congrArg _ (funext fun x => ind_congr (by omega))

/-- The points well inside the range. -/
def core (k : ℕ) : Finset ℤ := {s ∈ Icc (-(17 * 2 ^ k)) (17 * 2 ^ k) | Inside k s}

theorem inside_lt {s : ℤ} (h : Inside k s) : |s| < 17 * 2 ^ k := by
  have : (0 : ℤ) < 2 ^ k := by positivity
  unfold Inside at h; omega
theorem mem_core {s : ℤ} : s ∈ core k ↔ Inside k s :=
  ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_Icc.2 (abs_le.1 (inside_lt h).le), h⟩⟩

theorem sum_core (F : ℤ → ℝ≥0∞) : ∑ s ∈ core k, F s = ∑' s, if Inside k s then F s else 0 := by
  rw [tsum_eq_sum (s := core k) fun s hs => if_neg (mt mem_core.2 hs), sum_congr rfl fun s hs => if_pos (mem_core.1 hs)]

theorem cell_of {s : ℤ} (h : |s| < 17 * 2 ^ k) : ∃ c x : ℕ, c < 34 ∧ x < 2 ^ k ∧ s = 2 ^ k * (c - 17) + x := by
  obtain ⟨l, u⟩ := abs_lt.1 h
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ s + 17 * 2 ^ k by omega)
  have hy' : y < 34 * 2 ^ k := by zify; omega
  refine ⟨y / 2 ^ k, y % 2 ^ k, Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ (by positivity), ?_⟩
  have := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod y (2 ^ k))
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  linarith

theorem pr_pos {s : ℤ} (h : |s| < 17 * 2 ^ k) : 0 < pr k s := by
  obtain ⟨c, x, hc, hx, rfl⟩ := cell_of h
  have xr : (x : ℝ) < 2 ^ k := by exact_mod_cast hx
  rw [pr_cell k c (Int.natCast_nonneg x) (by exact_mod_cast hx.le)]
  refine div_pos ?_ (by positivity)
  rcases c.eq_zero_or_pos with rfl | c0
  · have : 0 < x := by have := (abs_lt.1 h).1; push_cast at this; omega
    rw [knot, zero_mul, zero_add, zero_add, knot_one]; positivity
  · exact add_pos_of_pos_of_nonneg (mul_pos (knot_pos c0 (by omega)) (by simpa using xr))
      (mul_nonneg (knot_nonneg _) (by positivity))

theorem bound_nonneg (hd : 2 ^ k = 2 ^ 39 * d) (c x : ℕ) : 0 ≤ bound k d c x := by
  refine add_nonneg (by split_ifs <;> positivity) (mul_nonneg (by split_ifs <;> norm_num) ?_)
  split_ifs with h
  · have := pr_line k c (x := x) (Int.natCast_nonneg x) (by exact_mod_cast (show x ≤ 2 ^ k by omega))
    push_cast at this
    exact div_nonneg (sq_nonneg _) (this ▸ pr_nonneg ..)
  · rfl

theorem sum_gap (hd : 2 ^ k = 2 ^ 39 * d) (d2 : 2 ≤ d) (a0 : 0 < a) (a1 : a ≤ 2 ^ 12) (hD : |D| ≤ d) :
    ∑ s ∈ core k, gap k a D s ≤ 0.51 * a ^ 2 * J * D ^ 2 / 4 ^ k := by
  let e : ℕ × ℕ → ℤ := fun y => 2 ^ k * (y.1 - 17) + y.2
  let F : ℤ → ℝ := fun s => if Inside k s then max 0 (gap k a D s) else 0
  have F0 (s) : 0 ≤ F s := by simp only [F]; split_ifs <;> simp
  calc _ ≤ ∑ s ∈ core k, F s := sum_le_sum fun s hs => by simp only [F, if_pos (mem_core.1 hs), le_max_right]
    _ ≤ ∑ s ∈ (range 34 ×ˢ range (2 ^ k)).image e, F s := sum_le_sum_of_subset_of_nonneg (fun s hs => by
        obtain ⟨c, x, hc, hx, rfl⟩ := cell_of (inside_lt (mem_core.1 hs))
        exact mem_image.2 ⟨(c, x), mem_product.2 ⟨mem_range.2 hc, mem_range.2 hx⟩, rfl⟩) fun s _ _ => F0 s
    _ ≤ ∑ y ∈ range 34 ×ˢ range (2 ^ k), a ^ 2 * D ^ 2 * bound k d y.1 y.2 := by
        refine (sum_image_le_of_nonneg fun s _ => F0 s).trans (sum_le_sum fun y hy => ?_)
        have b0 : 0 ≤ a ^ 2 * D ^ 2 * bound k d y.1 y.2 := mul_nonneg (by positivity) (bound_nonneg hd ..)
        simp only [F]
        split_ifs with h
        · exact max_le b0 (gap_le hd a0 a1 hD (mem_range.1 (mem_product.1 hy).1) (mem_range.1 (mem_product.1 hy).2) h)
        · exact b0
    _ ≤ _ := by
        rw [← mul_sum, sum_product]
        exact (mul_le_mul_of_nonneg_left (sum_bound hd d2) (by positivity)).trans (le_of_eq (by ring))

theorem sum_pr_le (A : Finset ℤ) (D : ℤ) : ∑ s ∈ A, pr k (s - D) ≤ 1 := by
  have := (ENNReal.sum_le_tsum (f := shift D (piece k)) A).trans (shift D (piece k)).tsum_coe.le
  simp only [shift_apply, piece_eq] at this
  rwa [← ENNReal.ofReal_sum_of_nonneg fun s _ => pr_nonneg .., ENNReal.ofReal_le_one] at this

theorem core_mass (hd : 2 ^ k = 2 ^ 39 * d) : 1 ≤ ∑ s ∈ core k, pr k s + 1.001 / 2 ^ 88 := by
  have s0 : 0 ≤ ∑ s ∈ core k, pr k s := sum_nonneg fun s _ => pr_nonneg ..
  rw [← ENNReal.one_le_ofReal, ENNReal.ofReal_add s0 (by norm_num), ENNReal.ofReal_sum_of_nonneg fun s _ => pr_nonneg ..,
    ← (piece k).tsum_coe]
  refine le_trans ?_ (add_le_add le_rfl (edge_le hd))
  rw [sum_core, edge, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun s => ?_
  split_ifs with h
  · rw [add_zero, piece_eq]
  · rw [zero_add]; exact piece_le_weight k s

theorem below_weight {x w : ℝ≥0∞} (ha : 1 < a) (h : x ≤ w) (hw : w ≠ ⊤) : x ^ a / w ^ (a - 1) ≤ w := by
  refine ENNReal.div_le_of_le_mul ((ENNReal.rpow_le_rpow h (by linarith)).trans ?_)
  by_cases z : w = 0
  · simp [z, show 0 < a by linarith]
  · conv_rhs => lhs; rw [← ENNReal.rpow_one w]
    rw [← ENNReal.rpow_add _ _ z hw, add_sub_cancel]

theorem moment : Moment := by
  intro k D a hk hD a2 a12
  obtain ⟨d, hd, d2⟩ := steps hk
  have ha : 1 < a := by linarith
  have Z0 := (zero_lt_one.trans_le (one_le_total k)).ne'
  have Z1 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (total_le hd)
  have J0 : 0 < J := lt_trans (by norm_num) eighth_lt
  set μ : ℝ := 1.001 / 2 ^ 88 with hμ
  have μ0 : 0 < μ := by positivity
  set Y : ℝ := 0.51 * a ^ 2 * J * D ^ 2 / 4 ^ k with hY
  have Y0 : 0 ≤ Y := by positivity
  have t1 : ∑ s ∈ core k, pr k (s - D) ^ a / pr k s ^ (a - 1) ≤ 1 + (a - 1) * μ + Y := by
    have g := sum_gap hd d2 (by linarith) a12 ((near_iff hd).1 hD)
    simp only [gap, sum_sub_distrib, ← mul_sum] at g
    nlinarith [sum_pr_le (k := k) (core k) D, core_mass hd]
  have t2 : ∑' s, piece k (s - D) ^ a / weight k s ^ (a - 1) ≤ .ofReal (1 + (a - 1) * μ + Y) + edge k := by
    refine le_trans ?_ (add_le_add (ENNReal.ofReal_le_ofReal t1) le_rfl)
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ => div_nonneg (Real.rpow_nonneg (pr_nonneg ..) _) (Real.rpow_nonneg (pr_nonneg ..) _),
      sum_core, edge, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun s => ?_
    split_ifs with h
    · rw [add_zero, weight, if_pos h, piece_eq, piece_eq, ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (pr_pos (inside_lt h)) _),
        ENNReal.ofReal_rpow_of_nonneg (pr_nonneg ..) (by linarith), ENNReal.ofReal_rpow_of_nonneg (pr_nonneg ..) (by linarith)]
    · rw [zero_add]
      exact below_weight ha (shift_le_weight h hD) (ne_top_of_le_ne_top Z1 (ENNReal.le_tsum s))
  calc renyi a (shift D (piece k)) (bar k)
      = tsum (weight k) ^ (a - 1) * ∑' s, piece k (s - D) ^ a / weight k s ^ (a - 1) := by
        rw [renyi, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun s => ?_
        rw [shift_apply, bar_apply hd, ENNReal.div_rpow_of_nonneg _ _ (by linarith), div_eq_mul_inv,
          ENNReal.inv_div (.inl (ENNReal.rpow_ne_top_of_nonneg (by linarith) Z1)) (.inl (by simp [Z0, Z1])),
          div_eq_mul_inv, div_eq_mul_inv]
        ring
    _ ≤ .ofReal (1 + μ) ^ (a - 1) * (.ofReal (1 + (a - 1) * μ + Y) + .ofReal μ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow (total_le hd) (by linarith)) (t2.trans (add_le_add le_rfl (edge_le hd)))
    _ ≤ _ := by
        have p : 0 ≤ (a - 1) * μ := mul_nonneg (by linarith) μ0.le
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith), ← ENNReal.ofReal_add (by positivity) μ0.le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e : 2 * μ ≤ 2 ^ (-86.9 : ℝ) :=
          calc 2 * μ ≤ 2 ^ (1 : ℝ) * 2 ^ (-87.99 : ℝ) := by rw [Real.rpow_one]; linarith [edge_num]
            _ = 2 ^ (1 + -87.99 : ℝ) := (Real.rpow_add two_pos ..).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        calc _ ≤ Real.exp μ ^ (a - 1) * Real.exp (a * μ + Y) := by
              gcongr
              · linarith [Real.add_one_le_exp μ]
              · linarith [Real.add_one_le_exp (a * μ + Y)]
          _ ≤ _ := by
              rw [← Real.exp_mul, ← Real.exp_add]
              exact Real.exp_le_exp.2 (by nlinarith)

theorem shift_conv (D D' : ℤ) (p p' : PMF ℤ) : shift (D + D') (conv p p') = conv (shift D p) (shift D' p') :=
  ext_mean fun g => by
    simp only [shift, conv, mean_map', mean_bind', mean_pure', add_add_add_comm]

theorem renyi_conv (ha : 1 < a) (p p' r r' : PMF ℤ) : renyi a (conv p r) (conv p' r') ≤ renyi a p p' * renyi a r r' :=
  renyi_bind_le_mul ha p p' fun _ _ => renyi_bind_left ha r r' _

theorem split : Split := by
  have halves (D : ℤ) : |D - D / 2 - D / 2| ≤ 1 ∧ 2 * ((D / 2) ^ 2 + (D - D / 2) ^ 2) ≤ D ^ 2 + 1 := by
    obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' D
    · rw [show 2 * q / 2 = q by omega]; exact ⟨abs_le.2 ⟨by omega, by omega⟩, by nlinarith⟩
    · rw [show (2 * q + 1) / 2 = q by omega]; exact ⟨abs_le.2 ⟨by omega, by omega⟩, by nlinarith⟩
  refine ⟨halves, fun k D a hk hD a2 a12 => ?_⟩
  have near {D' : ℤ} (h : -|D| ≤ D' ∧ D' ≤ |D|) : Near k D' :=
    le_trans (mul_le_mul_of_nonneg_left (abs_le.2 h) (by norm_num)) hD
  have n1 : Near k (D / 2) := near (by rcases abs_cases D with h | h <;> omega)
  have n2 : Near k (D - D / 2) := near (by rcases abs_cases D with h | h <;> omega)
  have h : 2 * (((D / 2 : ℤ) : ℝ) ^ 2 + ((D - D / 2 : ℤ) : ℝ) ^ 2) ≤ D ^ 2 + 1 := by exact_mod_cast (halves D).2
  have J0 : 0 < J := lt_trans (by norm_num) eighth_lt
  conv_lhs => rw [show D = D / 2 + (D - D / 2) by ring, shift_conv]
  refine (renyi_conv (by linarith) ..).trans ((mul_le_mul' (moment k _ a hk n1 a2 a12) (moment k _ a hk n2 a2 a12)).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have : 0.51 * a ^ 2 * J * (((D / 2 : ℤ) : ℝ) ^ 2 + ((D - D / 2 : ℤ) : ℝ) ^ 2) / 4 ^ k ≤
      0.51 * a ^ 2 * J * ((D ^ 2 + 1) / 2) / 4 ^ k := by gcongr; linarith
  rw [mul_add, add_div] at this
  linarith

end Pingo.Masks.Proof
