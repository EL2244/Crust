import Common.Ladder.Proof.Each
import Common.Ladder.Proof.Ring
import Common.Ladder.Statement.Forgery
import Common.Tools.Mean
/-! # The low part of a uniform key leaves room -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {α : Type} {n : ℕ}

theorem mean_each_prod (p : Fin n → PMF α) (f : Fin n → α → ℝ≥0∞) :
    mean (each n p) (fun v => ∏ i, f i (v i)) = ∏ i, mean (p i) (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [each_succ', mean_bind, mean_map, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mean_mul, ih, mean_mul_const]

/-- How far the low part of `x` lies under its largest size. -/
def spare (x : Fq) : ℕ := 4096 - (modpm x.val 8192).natAbs
theorem natAbs_modpm (x : Fq) : (modpm x.val 8192).natAbs ≤ 4096 := by unfold modpm; split_ifs <;> omega
theorem card_spare (j : ℕ) : #{x : Fq | spare x = j} ≤ 2048 := by
  have : #(range 1024 ×ˢ (univ : Finset Bool)) = 2048 := by simp
  rw [← this]
  refine card_le_card_of_injOn (fun x => (x.val / 8192, decide (x.val % 8192 ≤ 4096))) (fun x _ => ?_) fun x hx y hy e => ?_
  · have hx : x.val < 8380417 := ZMod.val_lt x
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range, mem_univ, and_true]; omega
  · have hx : spare x = j := (mem_filter.1 hx).2
    have hy : spare y = j := (mem_filter.1 hy).2
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [decide_eq_decide] at e2
    refine ZMod.val_injective _ ?_
    unfold spare modpm at hx hy
    generalize x.val = a at *; generalize y.val = b at *
    split_ifs at hx hy <;> omega
/-- The ratio of the exponential moment. -/
def ratio : ℝ≥0∞ := .ofReal (4 / 5)
theorem geometric (m : ℕ) : ∑ j ∈ range m, ratio ^ j ≤ 5 := by
  have : ∑ j ∈ range m, ((4 : ℝ) / 5) ^ j ≤ 5 := by
    rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
    have : 0 ≤ ((4 : ℝ) / 5) ^ m := by positivity
    linarith
  calc ∑ j ∈ range m, ratio ^ j = .ofReal (∑ j ∈ range m, ((4 : ℝ) / 5) ^ j) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        exact sum_congr rfl fun j _ => (ENNReal.ofReal_pow (by norm_num) j).symm
    _ ≤ .ofReal 5 := ENNReal.ofReal_le_ofReal this
    _ = 5 := by simp
theorem mean_spare : mean (unif Fq) (fun x => ratio ^ spare x) ≤ .ofReal (10240 / 8380417) := by
  have s : ∑ x : Fq, ratio ^ spare x ≤ 10240 := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := range 4097) (g := spare) fun x _ => mem_range.2 (by unfold spare; omega)]
    calc ∑ j ∈ range 4097, ∑ x with spare x = j, ratio ^ spare x ≤ ∑ j ∈ range 4097, 2048 * ratio ^ j := by
          refine sum_le_sum fun j _ => ?_
          rw [sum_congr rfl (g := fun _ => ratio ^ j) fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
          gcongr; exact_mod_cast card_spare j
      _ ≤ 2048 * 5 := by rw [← mul_sum]; gcongr; exact geometric _
      _ = 10240 := by norm_num
  rw [mean_unif, ZMod.card, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  exact ENNReal.div_le_div_right s _
theorem one_set (i : Fin 6) (I : Finset (Fin 256)) (hI : #I = 49) : mean (unif (Vec 6 Fq))
    (fun t => ind (49 * 4092 < ∑ k ∈ I, (low t (finProdFinEquiv (i, k))).natAbs)) ≤
      .ofReal ((10240 / 8380417) ^ 49 / (4 / 5) ^ 195) := by
  let J : Finset (Fin (6 * 256)) := I.map ⟨fun k => finProdFinEquiv (i, k), fun a b e => (Prod.mk.inj (finProdFinEquiv.injective e)).2⟩
  let f : Fin (6 * 256) → Fq → ℝ≥0∞ := fun c x => if c ∈ J then ratio ^ spare x else 1
  have r1 : ratio ≤ 1 := by unfold ratio; exact ENNReal.ofReal_le_one.2 (by norm_num)
  have prod : ∀ t : Vec 6 Fq, ∏ c, f c (t c) = ratio ^ ∑ k ∈ I, spare (t (finProdFinEquiv (i, k))) := fun t => by
    rw [prod_ite_mem, univ_inter, prod_map, prod_pow_eq_pow_sum]; rfl
  have m : mean (unif (Vec 6 Fq)) (fun t => ∏ c, f c (t c)) ≤ .ofReal ((10240 / 8380417) ^ 49) := by
    rw [← each_unif, mean_each_prod]
    have : ∀ c, mean (unif Fq) (f c) = if c ∈ J then mean (unif Fq) (fun x => ratio ^ spare x) else 1 := fun c => by
      by_cases h : c ∈ J <;> simp only [f, h, if_true, if_false, mean_const]
    simp only [this]
    rw [prod_ite_mem, univ_inter, prod_const, card_map, hI, ENNReal.ofReal_pow (by norm_num)]
    gcongr; exact mean_spare
  have mk := (markov _ _ (ratio ^ 195)).trans m
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num) 195,
    ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), mul_comm]
  refine le_trans ?_ mk
  refine mul_le_mul_right (mean_ind_mono _ fun t _ ht => ?_) _
  rw [prod]
  refine pow_le_pow_right_of_le_one' r1 ?_
  have : ∑ k ∈ I, spare (t (finProdFinEquiv (i, k))) + ∑ k ∈ I, (low t (finProdFinEquiv (i, k))).natAbs = 49 * 4096 := by
    rw [← sum_add_distrib]; simp only [low_form]
    exact (sum_congr rfl (g := fun _ => 4096) fun k _ => Nat.sub_add_cancel (natAbs_modpm _)).trans (by rw [sum_const, hI]; rfl)
  omega
theorem choose_le : Nat.choose 256 49 ≤ 2 ^ 177 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
/-- A uniform key lacks room with probability under `2^-230`. -/
theorem no_room : mean (unif (Vec 6 Fq)) (fun t => ind (¬ Room t)) ≤ .ofReal (1 / 2 ^ 230) := by
  calc mean (unif (Vec 6 Fq)) (fun t => ind (¬ Room t)) ≤ mean (unif (Vec 6 Fq)) fun t =>
        ind (∃ x ∈ (univ : Finset (Fin 6)) ×ˢ (univ : Finset (Fin 256)).powersetCard 49,
          49 * 4092 < ∑ k ∈ x.2, (low t (finProdFinEquiv (x.1, k))).natAbs) := mean_ind_mono _ fun t _ ht => by
        unfold Room at ht; push Not at ht
        obtain ⟨i, I, hI, h⟩ := ht
        exact ⟨(i, I), mem_product.2 ⟨mem_univ _, hI⟩, h⟩
    _ ≤ ∑ x ∈ (univ : Finset (Fin 6)) ×ˢ (univ : Finset (Fin 256)).powersetCard 49,
        ENNReal.ofReal ((10240 / 8380417) ^ 49 / (4 / 5) ^ 195) :=
        (mean_ind_exists_le _ _ _).trans (sum_le_sum fun x hx => one_set x.1 x.2 (mem_powersetCard.1 (mem_product.1 hx).2).2)
    _ ≤ _ := by
        rw [sum_const, card_product, card_powersetCard, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : ((6 * Nat.choose 256 49 : ℕ) : ℝ) ≤ 6 * 2 ^ 177 := by exact_mod_cast Nat.mul_le_mul_left 6 choose_le
        refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
        norm_num
/-- With room, the product of a challenge with the low part stays `β` under its worst case. -/
theorem size_room {t : Vec 6 Fq} (ht : Room t) (o : Out) : size (scale (sampleInBall o) (low t)) ≤ 49 * 4092 := by
  refine size_le_iff.2 fun c => ?_
  have hc : #{e : Fin 256 | sampleInBall o (c.modNat - e) ≠ 0} ≤ 49 := by
    calc #{e : Fin 256 | sampleInBall o (c.modNat - e) ≠ 0} ≤ ∑ e, (sampleInBall o (c.modNat - e)).natAbs := by
          rw [card_filter]; exact sum_le_sum fun e _ => by split_ifs <;> omega
      _ = ∑ e, (sampleInBall o e).natAbs := (Equiv.subLeft c.modNat).sum_comp fun e => (sampleInBall o e).natAbs
      _ ≤ 49 := sum_natAbs_sampleInBall o
  obtain ⟨I, hsub, -, hI⟩ := exists_subsuperset_card_eq (subset_univ _) hc (by simp)
  refine le_trans ?_ (ht c.divNat I (mem_powersetCard.2 ⟨subset_univ _, hI⟩))
  unfold scale ringMul
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [← sum_subset (subset_univ I) fun e _ he => ?_]
  · refine sum_le_sum fun e _ => ?_
    have := natAbs_sampleInBall_le o (c.modNat - e)
    rw [Int.natAbs_mul]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (one_mul _).le
    split_ifs <;> simpa using this
  · have : sampleInBall o (c.modNat - e) = 0 := by
      by_contra h; exact he (hsub (mem_filter.2 ⟨mem_univ _, h⟩))
    simp [this]
end Common.Ladder
