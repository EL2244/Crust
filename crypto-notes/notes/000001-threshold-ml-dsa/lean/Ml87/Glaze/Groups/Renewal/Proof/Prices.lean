import Ml87.Glaze.Groups.Renewal.Proof.Shifts
/-! # The even shift and the prices -/
noncomputable section
namespace Glaze.Game.Joined.Renewal
open Classical Finset Groups
variable {ρ : Row} {g : Generation}

theorem card_over {Z : Finset (Party g.ρ)} (d : Disjoint Z g.U) (le : #Z ≤ g.ρ.m) : #{x : g.Tops | Z ⊆ x.1} = (g.ρ.N - #g.U - #Z).choose (g.ρ.m - #Z) := by
  have sub := subset_compl_iff_disjoint_right.2 d
  rw [show g.ρ.N - #g.U = #g.Uᶜ by rw [card_compl, Fintype.card_fin], ← card_sdiff_of_subset sub, ← card_powersetCard]
  refine card_bij (fun x _ => x.1 \ Z) (fun x hx => ?_) (fun x hx y hy e => Subtype.ext ?_) fun Y hY => ?_
  · exact mem_powersetCard.2 ⟨sdiff_subset_sdiff (subset_compl_iff_disjoint_right.2 x.2.2) subset_rfl, by rw [card_sdiff_of_subset (mem_filter.1 hx).2, x.2.1]⟩
  · rw [← sdiff_union_of_subset (mem_filter.1 hx).2, e, sdiff_union_of_subset (mem_filter.1 hy).2]
  · obtain ⟨a, b⟩ := mem_powersetCard.1 hY
    have dis : Disjoint Y Z := disjoint_of_subset_left a sdiff_disjoint
    exact ⟨⟨Y ∪ Z, by rw [card_union_of_disjoint dis]; omega, subset_compl_iff_disjoint_right.1 (union_subset (a.trans sdiff_subset) sub)⟩,
      mem_filter.2 ⟨mem_univ _, subset_union_right⟩, union_sdiff_cancel_right dis⟩

theorem evenShift : EvenShift := fun g f => by
  have pos {z : ℕ} (h : z ≤ g.ρ.m) : ((g.ρ.N - #g.U).choose z : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (h.trans (room f))).ne'
  have closed (v) : g.price v = priceAt g.ρ #g.U v := by
    simp only [Generation.price, Generation.even, ← subset_compl_iff_disjoint_right]
    rw [sum_inside g.Uᶜ fun z => ((g.ρ.m.choose z / (g.ρ.N - #g.U).choose z : ℚ)) ^ 2 / narrow g.ρ z v, card_compl, Fintype.card_fin]
    exact sum_congr rfl fun z hz => by have := pos (mem_Icc.1 hz).2; rw [nsmul_eq_mul, div_mul_eq_div_div]; push_cast; field_simp
  refine ⟨fun k d => ?_, fun v => ⟨fun δ => ?_, closed v⟩⟩
  · rw [Generation.spread, sum_const, card_over d k.2.2.1, card_tops, Generation.even, nsmul_eq_mul, mul_one_div, div_eq_div_iff (pos le_rfl) (pos k.2.2.1)]
    exact_mod_cast (mul_comm ..).trans ((Nat.choose_mul k.2.2.1).symm.trans (mul_comm ..))
  · simp only [Generation.spread, sum_filter (p := fun x : g.Tops => _ ⊆ x.1), mul_sum, sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have := sum_inside x.1 fun z => (g.ρ.m.choose z / (g.ρ.N - #g.U).choose z : ℚ) / narrow g.ρ z v * δ x
    rw [x.2.1] at this
    rw [closed, priceAt, sum_mul, sum_congr rfl (g := fun k : Copy g.ρ => if k.set ⊆ x.1 then g.even k / narrow g.ρ #k.set v * δ x else 0) fun k _ => by split_ifs <;> ring,
      ← sum_filter, filter_filter, filter_congr (q := fun k : Copy g.ρ => k.set ⊆ x.1) fun k _ => ⟨fun h => h.2, fun h => ⟨x.2.2.mono_left h, h⟩⟩]
    exact this.trans (sum_congr rfl fun z _ => by rw [nsmul_eq_mul, div_mul_eq_div_div]; push_cast; ring)

theorem table : Table := by unfold Table share priceAt narrow; decide +kernel

theorem steps_wider (w v : ℚ) (z : ℕ) : (wider ρ w).steps z v = ⌈w * (1024 * ρ.groups.getD (z - 1) 0 * v ^ 2)⌉₊ := by
  have := List.getD_map ρ.groups 0 (n := z - 1) (w * ·)
  rw [mul_zero] at this
  simp only [Row.steps, wider, this]
  congr 1; ring
theorem widens : Widens := fun ρ w r ⟨hr, hN, c, hw⟩ v hv => by
  obtain ⟨v0, four⟩ := c v hv
  have own : v ^ 2 * priceAt ρ r v ≤ share ρ r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    exacts [le_max_left .., le_max_right ..]
  have w0 : 0 < w := by rcases hw with rfl | rfl | hw <;> linarith
  have base {z : ℕ} (hz : z ∈ Icc 1 ρ.m) : 0 < narrow ρ z v := div_pos (sub_pos.2 (by exact_mod_cast four z hz)) (by norm_num)
  have more (z : ℕ) : w * narrow ρ z v ≤ narrow (wider ρ w) z v := by
    rw [narrow, narrow, steps_wider, Row.steps]
    rcases hw with rfl | rfl | hw
    · simp
    · generalize 1024 * ρ.groups.getD (z - 1) 0 * v ^ 2 = x
      have key : 5 * ⌈x⌉₊ < 4 * ⌈5 / 4 * x⌉₊ + 5 := by
        by_cases x0 : 0 ≤ x
        · exact_mod_cast (by linarith [Nat.le_ceil (5 / 4 * x), Nat.ceil_lt_add_one x0] : (5 * ⌈x⌉₊ : ℚ) < 4 * ⌈5 / 4 * x⌉₊ + 5)
        · rw [Nat.ceil_eq_zero.2 (not_le.1 x0).le]; omega
      have : (5 * ⌈x⌉₊ : ℚ) ≤ 4 * ⌈5 / 4 * x⌉₊ + 4 := by exact_mod_cast Nat.le_of_lt_succ key
      linarith
    by_cases x0 : 0 ≤ 1024 * ρ.groups.getD (z - 1) 0 * v ^ 2
    · nlinarith [Nat.le_ceil (w * (1024 * ρ.groups.getD (z - 1) 0 * v ^ 2)), mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one x0).le w0.le]
    · rw [Nat.ceil_eq_zero.2 (not_le.1 x0).le]
      nlinarith [Nat.cast_nonneg (α := ℚ) ⌈w * (1024 * ρ.groups.getD (z - 1) 0 * v ^ 2)⌉₊]
  have pos {z : ℕ} (hz : z ∈ Icc 1 ρ.m) : (0 : ℚ) < (ρ.N - r).choose z :=
    Nat.cast_pos.2 (Nat.choose_pos ((mem_Icc.1 hz).2.trans (by rw [Row.m]; omega)))
  have wide {z : ℕ} (hz : z ∈ Icc 1 ρ.m) : 0 < narrow (wider ρ w) z v := (mul_pos w0 (base hz)).trans_le (more z)
  have one : 1 ∈ Icc 1 ρ.m := mem_Icc.2 ⟨le_rfl, Nat.succ_pos _⟩
  refine ⟨sum_pos' (fun z hz => div_nonneg (by positivity) (mul_pos (pos hz) (wide hz)).le) ⟨1, one, div_pos ?_ (mul_pos (pos one) (wide one))⟩, ?_⟩
  · have : (wider ρ w).windows 1 = 1 := by simp [Row.windows]
    rw [this, Nat.choose_one_right, Nat.cast_one, mul_one]
    exact pow_pos (Nat.cast_pos.2 (Nat.succ_pos _)) 2
  · refine le_trans ?_ (div_le_div_of_nonneg_right own (by positivity))
    rw [show v ^ 2 * priceAt ρ r v / (w * v ^ 2) = priceAt ρ r v / w by field_simp, priceAt, priceAt, sum_div]
    refine sum_le_sum fun z hz => ?_
    rw [div_div, mul_assoc, mul_comm _ w]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (pos hz) (mul_pos w0 (base hz))) (mul_le_mul_of_nonneg_left (more z) (pos hz).le)

theorem budget : Budget := fun n ρ w r width h sum v hv => by
  refine le_trans (sum_le_sum fun e he => (widens _ _ _ (h e (mem_range.1 he)).2 v ((h e (mem_range.1 he)).1.symm ▸ hv)).2) ?_
  simp only [← div_div, ← sum_div]
  exact div_le_div_of_nonneg_right sum (sq_nonneg v)

end Glaze.Game.Joined.Renewal
