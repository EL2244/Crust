import LowerBounds.Timelock.Proof.Far.Binary
/-! The binary schedule's average number of far keys, from above. -/
namespace LowerBounds.Timelock.Far
open Real Finset Filter
open scoped Classical ENNReal Topology

theorem count_res (W : ℕ) {r : ℤ} (hr : 0 < r) (a : ℤ) :
    (((Ioo (0 : ℤ) W).filter fun x => r ∣ x - a).card : ℝ) ≤ W / r + 1 := by
  have q0 : 0 ≤ (W : ℤ) / r := Int.ediv_nonneg (by positivity) hr.le
  have h : ((Ioo (0 : ℤ) W).filter fun x => r ∣ x - a).card ≤ (Icc (0 : ℤ) (W / r)).card := by
    refine card_le_card_of_injOn (fun x => x / r) ?_ ?_
    · intro x hx
      have := mem_Ioo.1 (mem_filter.1 (mem_coe.1 hx)).1
      exact mem_coe.2 (mem_Icc.2 ⟨Int.ediv_nonneg this.1.le hr.le, Int.ediv_le_ediv hr this.2.le⟩)
    · intro x hx z hz e
      have d : r ∣ x - z := by
        have := dvd_sub (mem_filter.1 (mem_coe.1 hx)).2 (mem_filter.1 (mem_coe.1 hz)).2
        rwa [sub_sub_sub_cancel_right] at this
      have m : x % r = z % r := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd d)
      have e' : x / r = z / r := e
      rw [← Int.mul_ediv_add_emod x r, ← Int.mul_ediv_add_emod z r, m, e']
  rw [Int.card_Icc] at h
  have h2 : ((((Ioo (0 : ℤ) W).filter fun x => r ∣ x - a).card : ℕ) : ℤ) ≤ W / r + 1 := by omega
  have h3 : (((W : ℤ) / r : ℤ) : ℝ) * r ≤ W := by exact_mod_cast Int.ediv_mul_le (W : ℤ) hr.ne'
  have h4 : (((W : ℤ) / r : ℤ) : ℝ) ≤ W / r := by rw [le_div_iff₀ (by exact_mod_cast hr)]; exact h3
  have h5 : ((((Ioo (0 : ℤ) W).filter fun x => r ∣ x - a).card : ℕ) : ℝ) ≤ (((W : ℤ) / r : ℤ) : ℝ) + 1 := by
    exact_mod_cast h2
  linarith

variable (ε : ℝ) (T H : ℕ)
noncomputable def fl (j : ℕ) : ℕ := (binLead 2 ε T j - H).toNat
noncomputable def fc : ℕ := (T + ⌊ε * T⌋ - H).toNat
noncomputable def upper (n : ℕ) : ℝ := ∑ j ∈ range n, (fl ε T H j : ℝ) / 2 ^ (j + 1) + fc ε T H / 2 ^ n

theorem binD_le (x : ℤ) : binD 2 ε T x ≤ T + ⌊ε * T⌋ := by
  unfold binD; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem level_split (n : ℕ) {x : ℤ} (hx : x ≠ 0) : (binD 2 ε T x - H).toNat ≤
    ∑ j ∈ range n, (if (2 : ℤ) ^ (j + 1) ∣ x - 2 ^ j then fl ε T H j else 0) +
      if (2 : ℤ) ^ n ∣ x - 0 then fc ε T H else 0 := by
  have dv : ∀ j, (2 : ℤ) ^ j ∣ x ↔ j ≤ padicValInt 2 x := fun j => by
    have := padicValInt_dvd_iff (p := 2) j x
    push_cast at this
    simp [this, hx]
  by_cases h : padicValInt 2 x < n
  · set v := padicValInt 2 x with hv
    obtain ⟨t, ht⟩ := (dv v).2 le_rfl
    have odd : ¬ (2 : ℤ) ∣ t := fun ⟨s, hs⟩ => by
      have := (dv (v + 1)).1 ⟨s, by rw [ht, hs]; ring⟩
      omega
    obtain ⟨s, hs⟩ : (2 : ℤ) ∣ t - 1 := by omega
    have hd : (2 : ℤ) ^ (v + 1) ∣ x - 2 ^ v := ⟨s, by
      calc x - 2 ^ v = 2 ^ v * (t - 1) := by rw [mul_sub, ← ht]; ring
        _ = _ := by rw [hs]; ring⟩
    have := single_le_sum (f := fun j => if (2 : ℤ) ^ (j + 1) ∣ x - 2 ^ j then fl ε T H j else 0)
      (fun _ _ => Nat.zero_le _) (mem_range.2 h)
    simp only [if_pos hd] at this
    have e : (binD 2 ε T x - H).toNat = fl ε T H v := by simp only [binD, if_neg hx, fl, hv]
    omega
  · rw [if_pos (by rw [sub_zero]; exact (dv n).2 (by omega))]
    have := binD_le ε T x
    simp only [fc]; omega

theorem far_le {y : ℕ} {W : ℕ} (hW : (y : ℤ) + (T + ⌊ε * T⌋) < W) : (binSched 2 ε T).far H y ≤
    (((Ioo (0 : ℤ) W).filter fun x => (y : ℤ) + H < x ∧ x - binD 2 ε T x ≤ y).card : ℝ≥0∞) := by
  have sub : Subtype.val '' {k | (y : ℤ) + H < (binSched 2 ε T).view k ∧ (binSched 2 ε T).made k ≤ y} ⊆
      ((Ioo (0 : ℤ) W).filter fun x => (y : ℤ) + H < x ∧ x - binD 2 ε T x ≤ y : Finset ℤ) := by
    rintro _ ⟨k, ⟨a, b⟩, rfl⟩
    have := binD_le ε T k.1
    simp only [binSched] at a b
    exact mem_coe.2 (mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, by omega⟩, a, b⟩)
  have h := Set.encard_le_encard sub
  rw [Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard] at h
  simpa [Sched.far] using ENat.toENNReal_le.2 h

theorem sum_far_le (n Y W : ℕ) (hW : (Y : ℤ) + (T + ⌊ε * T⌋) ≤ W) : ∑ y ∈ range Y, (binSched 2 ε T).far H y ≤
    ENNReal.ofReal (W * upper ε T H n + (∑ j ∈ range n, (fl ε T H j : ℝ) + fc ε T H)) := by
  set X := Ioo (0 : ℤ) W
  set N := ∑ y ∈ range Y, (X.filter fun x => (y : ℤ) + H < x ∧ x - binD 2 ε T x ≤ y).card with hN
  have s1 : N ≤ ∑ x ∈ X, (binD 2 ε T x - H).toNat := by
    have : N = ∑ x ∈ X, ((range Y).filter fun y : ℕ => (y : ℤ) + H < x ∧ x - binD 2 ε T x ≤ y).card := by
      simp only [hN, card_filter]; exact sum_comm
    rw [this]
    refine sum_le_sum fun x _ => ?_
    have := card_le_card_of_injOn (s := (range Y).filter fun y : ℕ => (y : ℤ) + H < x ∧ x - binD 2 ε T x ≤ y)
      (t := Ico (x - binD 2 ε T x) (x - H)) (fun y => (y : ℤ))
      (fun y hy => by
        have := (mem_filter.1 (mem_coe.1 hy)).2
        exact mem_coe.2 (mem_Ico.2 ⟨this.2, show (y : ℤ) < x - H by omega⟩))
      (fun a _ b _ e => Int.ofNat_inj.1 e)
    rw [Int.card_Ico] at this
    omega
  have s2 := s1.trans (sum_le_sum fun x hx => level_split ε T H n (x := x) (mem_Ioo.1 hx).1.ne')
  rw [sum_add_distrib, sum_comm] at s2
  simp only [← sum_filter, sum_const, smul_eq_mul] at s2
  have s3 : (N : ℝ) ≤ ∑ j ∈ range n, ((X.filter fun x => (2 : ℤ) ^ (j + 1) ∣ x - 2 ^ j).card : ℝ) * fl ε T H j +
      ((X.filter fun x => (2 : ℤ) ^ n ∣ x - 0).card : ℝ) * fc ε T H := by exact_mod_cast s2
  have s4 : (N : ℝ) ≤ W * upper ε T H n + (∑ j ∈ range n, (fl ε T H j : ℝ) + fc ε T H) := by
    refine s3.trans ?_
    have a : ∑ j ∈ range n, ((X.filter fun x => (2 : ℤ) ^ (j + 1) ∣ x - 2 ^ j).card : ℝ) * fl ε T H j ≤
        ∑ j ∈ range n, (W * ((fl ε T H j : ℝ) / 2 ^ (j + 1)) + fl ε T H j) := sum_le_sum fun j _ => by
      have := mul_le_mul_of_nonneg_right (count_res W (r := 2 ^ (j + 1)) (by positivity) (2 ^ j))
        (Nat.cast_nonneg (α := ℝ) (fl ε T H j))
      refine this.trans (le_of_eq ?_)
      push_cast; ring
    have b := mul_le_mul_of_nonneg_right (count_res W (r := 2 ^ n) (by positivity) 0)
      (Nat.cast_nonneg (α := ℝ) (fc ε T H))
    rw [sum_add_distrib, ← mul_sum] at a
    have e : ((W : ℝ) / ((2 ^ n : ℤ) : ℝ) + 1) * fc ε T H = W * ((fc ε T H : ℝ) / 2 ^ n) + fc ε T H := by
      push_cast; ring
    rw [e] at b
    simp only [upper, mul_add]
    linarith
  calc _ ≤ ∑ y ∈ range Y, ((X.filter fun x => (y : ℤ) + H < x ∧ x - binD 2 ε T x ≤ y).card : ℝ≥0∞) :=
        sum_le_sum fun y hy => far_le ε T H (by have := mem_range.1 hy; omega)
    _ = ENNReal.ofReal N := by rw [ENNReal.ofReal_natCast, hN, Nat.cast_sum]
    _ ≤ _ := ENNReal.ofReal_le_ofReal s4

theorem bin_upper (n : ℕ) : limsup ((binSched 2 ε T).avg H) atTop ≤ ENNReal.ofReal (upper ε T H n) := by
  set M := (T + ⌊ε * T⌋).toNat
  set C := M * upper ε T H n + (∑ j ∈ range n, (fl ε T H j : ℝ) + fc ε T H)
  have lim : Tendsto (fun Y : ℕ => ENNReal.ofReal (upper ε T H n + C / Y)) atTop
      (𝓝 (ENNReal.ofReal (upper ε T H n))) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_const_nhds (x := upper ε T H n)).add (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [← lim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 1] with Y hY
  have Y0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have h := sum_far_le ε T H n Y (Y + M) (by push_cast; omega)
  have e : upper ε T H n + C / Y =
      (((Y + M : ℕ) : ℝ) * upper ε T H n + (∑ j ∈ range n, (fl ε T H j : ℝ) + fc ε T H)) / Y := by
    simp only [C]; push_cast; field_simp; ring
  rw [e, ENNReal.ofReal_div_of_pos Y0, ENNReal.ofReal_natCast]
  exact ENNReal.div_le_div_right h _

theorem level_le {ε : ℝ} (hε : 0 < ε) (T H j : ℕ) : (fl ε T H j : ℝ) / 2 ^ (j + 1) ≤ 1 / ε + 1 / 2 := by
  have p : (0 : ℝ) < 2 ^ j := by positivity
  have q : 0 < 1 / ε := by positivity
  rw [div_le_iff₀ (by positivity)]
  by_cases h : binLead 2 ε T j - H ≤ 0
  · rw [fl, Int.toNat_eq_zero.2 h, Nat.cast_zero]; positivity
  · have a : (fl ε T H j : ℤ) ≤ 2 ^ j - 2 + ⌈((2 : ℝ) ^ (j + 1) - 1) / ε⌉ := by
      have : binLead 2 ε T j ≤ 2 ^ j - 2 + ⌈((2 : ℝ) ^ (j + 1) - 1) / ε⌉ := min_le_right _ _
      simp only [fl]; omega
    have b : (fl ε T H j : ℝ) ≤ 2 ^ j - 2 + (⌈((2 : ℝ) ^ (j + 1) - 1) / ε⌉ : ℤ) := by exact_mod_cast a
    have c := (Int.ceil_lt_add_one (((2 : ℝ) ^ (j + 1) - 1) / ε)).le
    have d : ((2 : ℝ) ^ (j + 1) - 1) / ε = 1 / ε * 2 ^ (j + 1) - 1 / ε := by ring
    rw [pow_succ] at *
    nlinarith

end LowerBounds.Timelock.Far
