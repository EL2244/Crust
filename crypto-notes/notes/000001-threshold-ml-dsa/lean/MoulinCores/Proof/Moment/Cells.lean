import MoulinCores.Proof.Moment.Fix

/-! # From cells to covers -/
noncomputable section
namespace MoulinCores.Moment
open Common Common.Gauss Finset Real
open scoped ENNReal
set_option exponentiation.threshold 1200
set_option maxRecDepth 8000

theorem Costs.mono {m b b' : ℝ} (h : Costs m b) (hb : b ≤ b') : Costs m b' := by
  obtain ⟨up, dn, h1, h2, h3, h4⟩ := h; exact ⟨up, dn, h1, h2, h3, h4.trans hb⟩
theorem Cover.mono {I J : Set ℝ} {K K' : ℝ} (h : Cover I K) (hJ : J ⊆ I) (hK : K ≤ K') : Cover J K' := by
  obtain ⟨f, h1, h2, h3⟩ := h
  exact ⟨f, h1, fun m hm => h2 m (hJ hm), fun s c hs hs' => (h3 s c hs hs').trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩
theorem Cover.union {I J : Set ℝ} {K K' : ℝ} (h : Cover I K) (h' : Cover J K') (k : 0 ≤ K) (k' : 0 ≤ K') : Cover (I ∪ J) (K + K') := by
  obtain ⟨f, h1, h2, h3⟩ := h
  obtain ⟨g, g1, g2, g3⟩ := h'
  refine ⟨fun m => f m + g m, fun m => add_nonneg (h1 m) (g1 m), fun m hm => ?_, fun s c hs hs' => ?_⟩
  · exact hm.elim (fun hm => (h2 m hm).mono (by linarith [g1 m])) fun hm => (g2 m hm).mono (by linarith [h1 m])
  · simp only [ENNReal.ofReal_add (h1 _) (g1 _)]
    rw [ENNReal.tsum_add, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (h3 s c hs hs') (g3 s c hs hs')
theorem cover_empty : Cover ∅ 0 := ⟨fun _ => 0, fun _ => le_rfl, fun _ h => h.elim, fun _ _ _ _ => by simp⟩

/-- The points of a fine grid in an interval. -/
theorem count_grid {a b v s c : ℝ} (hab : a ≤ b) (hv : 0 ≤ v) (hs : s ≠ 0) (hs' : |s| ≤ 1 / 24000) :
    ∑' z : ℤ, ENNReal.ofReal (if a ≤ s * z + c ∧ s * z + c ≤ b then v else 0) ≤ .ofReal ((b - a + 1 / 24000) * v / |s|) := by
  wlog h : 0 < s generalizing a b s c
  · have := this (a := -b) (b := -a) (s := -s) (c := -c) (by linarith) (neg_ne_zero.2 hs) (by rwa [abs_neg])
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hs))
    rw [abs_neg, show -a - -b = b - a by ring] at this
    refine le_trans (le_of_eq (tsum_congr fun z => ?_)) this
    congr 1; refine if_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ rfl rfl
  rw [abs_of_pos h] at hs' ⊢
  have mem (z : ℤ) : (a ≤ s * z + c ∧ s * z + c ≤ b) ↔ z ∈ Icc ⌈(a - c) / s⌉ ⌊(b - c) / s⌋ := by
    rw [mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ h, le_div_iff₀ h]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp only [mem]
  rw [tsum_eq_sum (s := Icc ⌈(a - c) / s⌉ ⌊(b - c) / s⌋) fun z hz => by rw [if_neg hz, ENNReal.ofReal_zero],
    sum_congr rfl fun z hz => by rw [if_pos hz], sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ hv
  have e : (b - a) / s + 1 ≤ (b - a + 1 / 24000) / s := by rw [add_div]; gcongr; rw [le_div_iff₀ h]; linarith
  refine le_trans ?_ e
  rw [Int.card_Icc]
  have f1 := Int.floor_le ((b - c) / s); have f2 := Int.le_ceil ((a - c) / s)
  have f3 : (b - c) / s - (a - c) / s = (b - a) / s := by ring
  rcases le_total 0 (⌊(b - c) / s⌋ + 1 - ⌈(a - c) / s⌉) with p | p
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg p]; push_cast; linarith
  · rw [Int.toNat_eq_zero.2 p, Nat.cast_zero]
    have : 0 ≤ (b - a) / s := div_nonneg (by linarith) h.le
    linarith

theorem cover_cell {a b F p p' : ℝ} (hab : a ≤ b) (hF : 0 ≤ F) (hp : 0 ≤ p) (hp' : 0 ≤ p')
    (h : ∀ m, a ≤ m → m ≤ b → Costs m (F * p) ∧ Costs (-m) (F * p')) : Cover (Set.Icc a b) ((b - a + 1 / 24000) * (F * (p + p'))) := by
  have n (P : Prop) [Decidable P] {x : ℝ} (hx : 0 ≤ x) : 0 ≤ if P then F * x else 0 := by split_ifs <;> positivity
  refine ⟨fun m => (if a ≤ m ∧ m ≤ b then F * p else 0) + if -b ≤ m ∧ m ≤ -a then F * p' else 0,
    fun m => add_nonneg (n _ hp) (n _ hp'), fun m hm => ?_, fun s c hs hs' => ?_⟩
  · rcases le_total 0 m with h0 | h0
    · rw [abs_of_nonneg h0] at hm
      exact (h m hm.1 hm.2).1.mono (by beta_reduce; rw [if_pos (⟨hm.1, hm.2⟩ : a ≤ m ∧ m ≤ b)]; linarith [n (-b ≤ m ∧ m ≤ -a) hp'])
    · rw [abs_of_nonpos h0] at hm
      have := (h (-m) hm.1 hm.2).2
      rw [neg_neg] at this
      exact this.mono (by beta_reduce; rw [if_pos (⟨by linarith [hm.2], by linarith [hm.1]⟩ : -b ≤ m ∧ m ≤ -a)]; linarith [n (a ≤ m ∧ m ≤ b) hp])
  · simp only [ENNReal.ofReal_add (n _ hp) (n _ hp')]
    rw [ENNReal.tsum_add]
    refine (add_le_add (count_grid hab (by positivity) hs hs') (count_grid (by linarith) (by positivity) hs hs')).trans ?_
    have : 0 ≤ b - a := by linarith
    rw [← ENNReal.ofReal_add (by positivity) (div_nonneg (mul_nonneg (by linarith) (by positivity)) (abs_nonneg _))]
    exact le_of_eq (by congr 1; ring)

theorem weigh_ge {w F p : ℕ} {x y : ℝ} (hy : 0 ≤ y) (hF : U * (2 ^ 128 * U) * x ≤ F) (hp : U * y ≤ p) :
    ((w : ℝ) / 100 + 1 / 24000) * (x * y) ≤ weigh w F p / U := by
  have u := U_pos
  rw [le_div_iff₀ u]
  refine le_trans ?_ (le_div_succ _ _ (by positivity))
  have := mul_le_mul hF hp (by positivity) (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity)]; simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this ⊢
  calc _ = (240 * w + 1) * (U * (2 ^ 128 * U) * x * (U * y)) := by
        have : (2 : ℝ) ^ 1152 = 2 ^ 128 * U * U := by unfold U; rw [← pow_add, ← pow_add]
        rw [this]; ring
    _ ≤ _ := by gcongr

theorem succ_ratio {a c d : ℕ} {x : ℝ} (hd : 0 < d) (h : U * x ≤ a) : U * (c / d * x) ≤ (c * a / d + 1 : ℕ) := by
  refine le_trans ?_ (le_div_succ _ _ hd)
  push_cast
  calc _ = c * (U * x) / d := by ring
    _ ≤ _ := by gcongr

theorem slopeOf_ge {R S : ℕ} {σ : ℝ} (hS : 0 < S) (h : 2 ^ 128 * U * 100 * σ ≤ R) :
    2.8 / 10 ^ 12 + 107 / 153 * σ ≤ slopeOf R S / U * (S / (2 ^ 128 * U)) := by
  have u := U_pos
  have s : (0 : ℝ) < S := by exact_mod_cast hS
  have a := le_div_succ (R * 107) 15300 (by norm_num)
  have b := le_div_succ (7 * 2 ^ 640) 2500000000000 (by norm_num)
  have c := le_div_succ ((R * 107 / 15300 + 1 + (7 * 2 ^ 640 / 2500000000000 + 1)) * one) S hS
  rw [← slopeOf, Nat.cast_mul, one_cast, Nat.cast_add, div_le_iff₀ s] at c
  generalize ((R * 107 / 15300 + 1 : ℕ) : ℝ) = A at a c
  generalize ((7 * 2 ^ 640 / 2500000000000 + 1 : ℕ) : ℝ) = B at b c
  have e : ((7 * 2 ^ 640 : ℕ) : ℝ) = 7 * (2 ^ 128 * U) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, U, ← pow_add]
  rw [e] at b; push_cast at a b
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  refine le_trans ?_ c
  rw [← mul_assoc, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ u.le
  generalize 2 ^ 128 * U = V at h b
  linarith

theorem max_le_sub {a b : ℕ} {x : ℝ} (h : x * 100 = a - b) : max x 0 * 100 ≤ (a - b : ℕ) ∧ (((a - b : ℕ) : ℝ) / 100) ^ 2 ≤ max x 0 ^ 2 := by
  rcases le_total b a with hab | hab
  · have : (b : ℝ) ≤ a := by exact_mod_cast hab
    rw [Nat.cast_sub hab, max_eq_left (by linarith), ← h]; exact ⟨le_rfl, le_of_eq (by ring)⟩
  · have : (a : ℝ) ≤ b := by exact_mod_cast hab
    rw [Nat.sub_eq_zero_of_le hab, max_eq_right (by linarith)]; simp

theorem side_ge {i a b c d : ℕ} {x y : ℝ} (hx : x * 100 = a - b) (hy : y * 100 = c - d) :
    2 ^ 128 * U * 100 * ((wt 0 - wt ((i : ℤ) - 60)) * (max x 0 * bell (max y 0))) ≤ (gapHi i * times (a - b) (c - d) : ℕ) := by
  have t := times_ge (max_le_sub hx).1 (by positivity) (max_le_sub hy).2
  have b0 := bell_pos (max y 0)
  have u := U_pos
  push_cast
  refine le_trans (le_of_eq (by ring)) (mul_le_mul (gap_le i) t (by positivity) (Nat.cast_nonneg _))

theorem rise_le {l u S : ℕ} {l' u' : ℝ} (hS : 0 < S) (hl : l' * 100 = l - 6100) (hu : u' * 100 = u - 6100) :
    rise l' u' ≤ slopeOf (riseHi l u) S / U * (S / (2 ^ 128 * U)) := by
  refine le_trans (le_of_eq ?_) (slopeOf_ge hS (total_ge (g := fun i => (wt 0 - wt ((i : ℤ) - 60)) *
    (max (i - 60 - l') 0 * bell (max (i - 60 - u') 0))) fun i _ => side_ge (by push_cast; linarith) (by push_cast; linarith)))
  rw [rise, mul_sum]; congr 1
  refine (sum_Icc_up 60 _).trans (sum_congr rfl fun i _ => ?_)
  push_cast; ring
theorem fall_le {l u S : ℕ} {l' u' : ℝ} (hS : 0 < S) (hl : l' * 100 = l - 6100) (hu : u' * 100 = u - 6100) :
    fall l' u' ≤ slopeOf (fallSide l u) S / U * (S / (2 ^ 128 * U)) := by
  refine le_trans (le_of_eq ?_) (slopeOf_ge hS (total_ge (g := fun i => (wt 0 - wt ((i : ℤ) - 60)) *
    (max (u' - (i - 60)) 0 * bell (max (l' - (i - 60)) 0))) fun i _ => side_ge (by push_cast; linarith) (by push_cast; linarith)))
  rw [fall, mul_sum]; congr 1
  refine (sum_Icc_up 60 _).trans (sum_congr rfl fun i _ => ?_)
  push_cast; ring

theorem envelope {lo k : ℕ} {m y : ℝ} (hm : (lo : ℝ) / 100 ≤ m) (hy : (k : ℝ) / 275400000 ≤ y) :
    U * (exp (-(107 / 1620 * m ^ 2)) * exp (-y)) ≤ raise 1 downHi (1819 * (lo * lo) + k) := by
  rw [← exp_add, ← neg_add]
  refine down_hi ?_
  have : ((lo : ℝ) / 100) ^ 2 ≤ m ^ 2 := by gcongr
  push_cast; nlinarith

/-- A sound cell: the value that it passes on covers the cell. -/
def Sound (cell : ℕ → ℕ → (ℕ → Bool) → Bool) : Prop := ∀ lo w k, cell lo w k = true →
  ∃ b : ℕ, k b = true ∧ Cover (Set.Icc ((lo : ℝ) / 100) ((lo + w : ℕ) / 100)) (b / U)

theorem run_sound {cell} (h : Sound cell) (w T : ℕ) : ∀ n lo acc, run cell w T n lo acc = true →
    ∃ K : ℝ, 0 ≤ K ∧ acc / U + K ≤ T / U ∧ Cover (Set.Ico ((lo : ℝ) / 100) ((lo + n * w : ℕ) / 100)) K
  | 0, lo, acc, e => ⟨0, le_rfl, by
      have : (acc : ℝ) ≤ T := by exact_mod_cast of_decide_eq_true e
      have := U_pos; rw [add_zero]; gcongr, cover_empty.mono (by simp) le_rfl⟩
  | n + 1, lo, acc, e => by
    obtain ⟨b, hb, c⟩ := h lo w _ e
    simp only [force_eq] at hb
    obtain ⟨K, k0, k1, c'⟩ := run_sound h w T n _ _ hb
    have b0 : 0 ≤ (b : ℝ) / U := div_nonneg (Nat.cast_nonneg _) U_pos.le
    refine ⟨b / U + K, by positivity, by rw [Nat.cast_add, add_div] at k1; linarith, (c.union c' b0 k0).mono (fun m hm => ?_) le_rfl⟩
    rcases le_or_gt m ((lo + w : ℕ) / 100) with p | p
    · exact .inl ⟨hm.1, p⟩
    · exact .inr ⟨p.le, hm.2.trans_eq (by congr 2; ring)⟩

end MoulinCores.Moment
