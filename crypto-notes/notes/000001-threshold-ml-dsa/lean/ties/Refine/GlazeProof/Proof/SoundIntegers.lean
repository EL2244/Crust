import Refine.GlazeProof.Proof.SoundEqs
/-! # The relation in integers -/
noncomputable section
namespace Refine.Glaze.Argument
open Finset Classical

variable {s : Input} {w : Place → F}

theorem half_vals : half 3 = 364 ∧ half 4 = 3280 ∧ half 5 = 29524 ∧ half 6 = 265720 ∧ half 8 = 21523360 ∧ half 10 = 1743392200 := by
  decide
theorem Eqs.num_le (h : Eqs s w) (i m : ℕ) (hi : i + m ≤ 59) : |num w Argument.digit i m| ≤ half m :=
  Argument.num_le fun k hk => h.digit _ (by omega)
theorem Eqs.dir_le (h : Eqs s w) (t : ℕ) (ht : t < 257) : |dirOf w t| ≤ half 4 :=
  digits_le _ 4 fun k hk => digit_small (h.aDigit k hk t ht)
theorem sum_sq_le {x : ℕ → ℤ} {n : ℕ} {c : ℤ} (h : ∀ t < n, |x t| ≤ c) : ∑ t ∈ range n, x t ^ 2 ≤ n * c ^ 2 := by
  have := sum_le_card_nsmul (range n) (fun t => x t ^ 2) (c ^ 2) fun t ht => by
    have := h t (mem_range.1 ht)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  simpa using this
theorem Eqs.norm_le (h : Eqs s w) : ∑ t ∈ range 257, dirOf w t ^ 2 ≤ 4101 ^ 2 := by
  obtain ⟨-, h4, -, -, h8, -⟩ := half_vals
  have a := sum_sq_le h.dir_le
  have b := abs_le.1 (h.num_le 0 8 (by decide))
  have c : 0 ≤ ∑ t ∈ range 257, dirOf w t ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [h4] at a
  have := cast_inj h.norm (by rw [abs_lt]; constructor <;> omega)
  omega

theorem Eqs.kappa0 (h : Eqs s w) : |kappaOf w 0| ≤ half 5 := by
  have b : |num w Argument.keyDigit 0 5| ≤ half 5 := Argument.num_le fun k hk => h.keyDigit _ (by omega)
  have := half_vals.2.2.1
  rw [kappaOf, Reading.kappa, if_pos (by decide), one_plain, h.key0, minAbs_cast (by omega)]; exact b
theorem Eqs.kappa (h : Eqs s w) (m : ℕ) (hm : m < 256) (h0 : m ≠ 0) : |kappaOf w m| ≤ half 3 := by
  have h3 := half_vals.1
  have b : ∀ t < 128, |num w Argument.keyDigit (5 + 3 * (t - 1)) 3| ≤ half 3 := fun t ht =>
    Argument.num_le fun k hk => h.keyDigit _ (by omega)
  rw [kappaOf, Reading.kappa]
  split_ifs with c1 c2
  · have := b m c1
    rw [one_plain, h.key m c1 h0, minAbs_cast (by omega)]; exact this
  · simp [h3]
  · have := b (256 - m) (by omega)
    rw [one_plain, h.key _ (by omega) (by omega), ← Int.cast_neg, minAbs_cast (by rw [abs_neg]; omega), abs_neg]; exact this
theorem turned_le (hw : WellFormed s) (m t : ℕ) : |turned s.challenge m t| ≤ 1 := by
  have g : ∀ i, |s.challenge.getD i 0| ≤ 1 := fun i => by
    rcases Nat.lt_or_ge i s.challenge.length with c | c
    · rw [List.getD_eq_getElem _ _ c]; exact abs_le.2 (hw.2.2.2.2.1 _ (List.getElem_mem c))
    · rw [List.getD_eq_default _ _ c]; decide
  unfold turned
  split_ifs
  · exact g _
  · rw [abs_neg]; exact g _
theorem Eqs.product_le (h : Eqs s w) (hw : WellFormed s) (t : ℕ) : |productOf s w t| ≤ 122344 := by
  obtain ⟨h3, -, h5, -⟩ := half_vals
  have term : ∀ m c, |kappaOf w m| ≤ c → |turned s.challenge m t * kappaOf w m| ≤ c := fun m c hc => by
    rw [abs_mul]
    exact (mul_le_mul (turned_le hw m t) hc (abs_nonneg _) zero_le_one).trans_eq (one_mul c)
  rw [productOf, sum_range_succ']
  refine (abs_add_le _ _).trans ?_
  have a := term 0 _ h.kappa0
  have b := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul (range 255)
    (fun m => |turned s.challenge (m + 1) t * kappaOf w (m + 1)|) (half 3) fun m hm =>
      term _ _ (h.kappa _ (by have := mem_range.1 hm; omega) (by omega)))
  simp only [card_range, nsmul_eq_mul, Nat.cast_ofNat] at b
  omega

/-- The entries of k are those of padded, and k is no longer than b. -/
theorem Eqs.pad (h : Eqs s w) (hw : WellFormed s) : (∀ t < 257, w (vecK t) = padded s w t) ∧
    ∑ t ∈ range 256, productOf s w t ^ 2 ≤ s.b ^ 2 ∧ ∑ t ∈ range 257, padded s w t ^ 2 ≤ s.b ^ 2 := by
  have h6 := half_vals.2.2.2.1
  have b1 := abs_le.1 (h.num_le 16 6 (by decide))
  have b2 := abs_le.1 (h.num_le 22 6 (by decide))
  have b3 := abs_le.1 (h.num_le 28 6 (by decide))
  have bp := sum_sq_le (n := 256) fun t _ => h.product_le hw t
  have p0 : 0 ≤ ∑ t ∈ range 256, productOf s w t ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb : (s.b : ℤ) ^ 2 < 2 ^ 32 := by
    have : s.b ^ 2 < (2 ^ 16) ^ 2 := Nat.pow_lt_pow_left hw.2.2.2.2.2.1 (by decide)
    exact_mod_cast this
  have b0 : 0 ≤ (s.b : ℤ) ^ 2 := sq_nonneg _
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ, (σ : ℤ) = half 6 + num w Argument.digit 16 6 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have eσ : w (vecK 256) = (σ : ℤ) := by rw [hσ, Int.cast_add, ← h.varsigma]; ring
  have sσ : (σ : ℤ) ^ 2 ≤ 531440 ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
  have s0 : 0 ≤ (σ : ℤ) ^ 2 := sq_nonneg _
  have kk : ∑ t ∈ range 257, w (vecK t) * w (vecK t) = ((∑ t ∈ range 256, productOf s w t ^ 2 + (σ : ℤ) ^ 2 : ℤ) : F) := by
    rw [sum_range_succ, eσ, sum_congr rfl fun t ht => by rw [h.product t (mem_range.1 ht)]]
    push_cast; simp only [sq]
  generalize hS : ∑ t ∈ range 256, productOf s w t ^ 2 = S at *
  have e1 : -(S + (σ : ℤ) ^ 2) - num w Argument.digit 22 6 = half 6 - s.b ^ 2 :=
    cast_inj (by rw [← h.padLow, kk]; push_cast; ring) (by rw [abs_lt]; constructor <;> omega)
  have e2 : S + (σ : ℤ) ^ 2 + 2 * σ - num w Argument.digit 28 6 = half 6 + s.b ^ 2 :=
    cast_inj (by rw [← h.padHigh, kk, eσ]; push_cast; ring) (by rw [abs_lt]; constructor <;> omega)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = half 6 + num w Argument.digit 22 6 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have root : Nat.sqrt ((s.b : ℤ) ^ 2 - S).toNat = σ := by
    have : ((s.b : ℤ) ^ 2 - S).toNat = σ * σ + r := by
      have : (s.b : ℤ) ^ 2 - S = (σ * σ + r : ℕ) := by push_cast; rw [← sq]; omega
      rw [this, Int.toNat_natCast]
    rw [this]; exact Nat.sqrt_add_eq σ (by omega)
  have top : padded s w 256 = σ := by rw [padded, if_neg (by decide), hS, root]
  refine ⟨fun t ht => ?_, by omega, ?_⟩
  · rcases Nat.lt_or_ge t 256 with c | c
    · rw [padded, if_pos c]; exact h.product t c
    · obtain rfl : t = 256 := by omega
      rw [top, eσ]
  · rw [sum_range_succ, top, sum_congr rfl fun t ht => by rw [padded, if_pos (mem_range.1 ht)], hS]; omega

theorem Eqs.inner_le (h : Eqs s w) (hw : WellFormed s) (hB : Bounded s) : |inner s w| ≤ 4500000000000 := by
  have cs := sum_mul_sq_le_sq_mul_sq (range 257) (padded s w) (rotate s (dirOf w))
  have k := (h.pad hw).2.2
  have f := hB.1 (dirOf w)
  have a := h.norm_le
  have hb : (s.b : ℤ) ^ 2 < 2 ^ 32 := by
    have : s.b ^ 2 < (2 ^ 16) ^ 2 := Nat.pow_lt_pow_left hw.2.2.2.2.2.1 (by decide)
    exact_mod_cast this
  have f0 : 0 ≤ ∑ t ∈ range 257, rotate s (dirOf w) t ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have m := mul_le_mul_of_nonneg_right (k.trans hb.le) f0
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |> abs_le.2
  unfold inner
  generalize ∑ t ∈ range 257, rotate s (dirOf w) t ^ 2 = R at *
  omega

/-- The one-hot vectors name the shell of the committed indices. -/
theorem Eqs.shell (h : Eqs s w) (hw : WellFormed s) : (w (tail 0)).val < 32 ∧ (w (tail 1)).val < 32 ∧
    ∀ ends : List ℕ, Reading.shellEnd ⟨1, w⟩ ends = (ends.getD (shellOf s w) 0 : ℕ) := by
  obtain ⟨t, ht, hJ⟩ := one_hot h.bitJ h.sumJ
  obtain ⟨u, hu, hJ'⟩ := one_hot h.bitJ' h.sumJ'
  have small : ∀ n : ℕ, n < 32 → (n : F).val = n := fun n hn => ZMod.val_cast_of_lt (hn.trans (by decide))
  have e0 : (w (tail 0)).val = (t + 32 - s.shifts.getD 0 0) % 32 := by
    rw [← h.indexJ, sum_hot hJ le_rfl, if_pos ht, small _ (Nat.mod_lt _ (by decide))]
  have e1 : (w (tail 1)).val = (u + 32 - s.shifts.getD 1 0) % 32 := by
    rw [← h.indexJ', sum_hot hJ' le_rfl, if_pos hu, small _ (Nat.mod_lt _ (by decide))]
  have s0 := hw.2.2.1
  have s1 := hw.2.2.2.1
  have zero : ∀ v < 32, v ≠ u → w (hotH v) = 0 := fun v hv c => by
    have := h.off v hv
    rwa [hJ' v hv, if_neg c, sub_zero, mul_one] at this
  have top : w (hotH u) = if 31 = t then 1 else 0 := by
    rw [← hJ 31 (by decide), ← h.sumH, sum_eq_single u (fun v hv c => zero v (mem_range.1 hv) c)
      fun c => absurd (mem_range.2 hu) c]
  refine ⟨by omega, by omega, fun ends => ?_⟩
  simp only [Reading.shellEnd, one_plain]
  rw [sum_hot hJ (by decide), sum_eq_single u (fun v hv c => by rw [zero v (mem_range.1 hv) c, mul_zero])
    (fun c => absurd (mem_range.2 hu) c), top]
  have i0 : ((w (tail 0)).val + s.shifts.getD 0 0) % 32 = t := by omega
  have i1 : ((w (tail 1)).val + s.shifts.getD 1 0) % 32 = u := by omega
  simp only [shellOf, i0, i1]
  by_cases c : t < 31
  · rw [if_pos c, if_pos c, if_neg (by omega), mul_zero, add_zero]
  · rw [if_neg c, if_neg c, if_pos (by omega), mul_one, zero_add]

theorem ends_lt (hB : Bounded s) (i : ℕ) : s.low.getD i 0 < 2 ^ 32 ∧ s.high.getD i 0 < 2 ^ 32 := by
  have g : ∀ l : List ℕ, (∀ x ∈ l, x < 2 ^ 32) → l.getD i 0 < 2 ^ 32 := fun l hl => by
    rcases Nat.lt_or_ge i l.length with c | c
    · rw [List.getD_eq_getElem _ _ c]; exact hl _ (List.getElem_mem c)
    · rw [List.getD_eq_default _ _ c]; decide
  exact ⟨g _ fun x hx => hB.2 x (List.mem_append_left _ hx), g _ fun x hx => hB.2 x (List.mem_append_right _ hx)⟩

theorem integers_of (s : Input) (w : Place → F) (hw : WellFormed s) (hB : Bounded s) (h : Eqs s w) :
    ∃ ρ n1 n0 rest : ℤ, s.low.getD (shellOf s w) 0 ≤ ρ ∧ ρ ≤ s.high.getD (shellOf s w) 0 ∧ inner s w = 9 ^ 6 * n1 + n0 ∧
    |n1| ≤ half 8 ∧ |n0| ≤ half 6 ∧ |rest| ≤ slack ∧ s.sent - w (tail 2) = -s.halfB2 - (s.m0 * ρ * n1 : ℤ) + rest := by
  obtain ⟨-, h4, -, h6, h8, h10⟩ := half_vals
  obtain ⟨-, -, hs⟩ := h.shell hw
  obtain ⟨l32, h32⟩ := ends_lt hB (shellOf s w)
  have b1 := abs_le.1 (h.num_le 8 4 (by decide))
  have b2 := abs_le.1 (h.num_le 12 4 (by decide))
  have b3 := abs_le.1 (h.num_le 34 8 (by decide))
  have b4 := h.num_le 42 6 (by decide)
  have b4' := abs_le.1 b4
  have b5 := abs_le.1 (h.num_le 48 10 (by decide))
  have b6 := abs_le.1 (digit_small (h.digit 58 (by decide)))
  have bi := abs_le.1 (h.inner_le hw hB)
  generalize hlo : s.low.getD (shellOf s w) 0 = lo at *
  generalize hhi : s.high.getD (shellOf s w) 0 = hi at *
  have eρ : w (vecK 257) = ((lo + half 4 + num w digit 8 4 : ℤ) : F) := by
    have := h.low
    rw [hs, hlo] at this
    push_cast; linear_combination this
  have eh : (hi : ℤ) - (lo + half 4 + num w digit 8 4) - num w digit 12 4 = half 4 := by
    refine cast_inj ?_ (by rw [abs_lt]; constructor <;> omega)
    have := h.high
    rw [hs, hhi, eρ] at this
    rw [← this]; push_cast; ring
  have ec : inner s w = 9 ^ 6 * num w digit 34 8 + num w digit 42 6 := by
    refine cast_inj ?_ (by rw [abs_lt]; constructor <;> omega)
    have := h.cut
    rw [h.top, sum_congr rfl fun t ht => by rw [(h.pad hw).1 t (mem_range.1 ht), h.rotated t (mem_range.1 ht)]] at this
    rw [inner]; push_cast; linear_combination this
  refine ⟨lo + half 4 + num w digit 8 4, num w digit 34 8, num w digit 42 6,
    num w digit 48 10 + 99514690 * (w (digit 58)).valMinAbs, by omega, by omega, ec, abs_le.2 b3, b4, ?_, ?_⟩
  · rw [slack, abs_le]; constructor <;> omega
  · have := h.score
    rw [eρ, h.top] at this
    push_cast at this ⊢
    linear_combination this

end Refine.Glaze.Argument
