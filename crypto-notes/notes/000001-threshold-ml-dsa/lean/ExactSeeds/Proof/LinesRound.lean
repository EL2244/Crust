import ExactSeeds.Proof.LinesRoundSteps
/-! # The rounding is exact -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common ExactSeeds.Lines

theorem round_both_range (w : Fq) : -1 ≤ both w ∧ both w ≤ 8380415 := by
  have h : ((4190208 : Fq) - 16 * w).val < 8380417 := ZMod.val_lt _
  unfold both
  simp only [q]
  split_ifs <;> omega
theorem round_kindW_lone (w : Fq) : kindW w = .lone ↔ both w = -1 := by
  unfold kindW; split_ifs <;> simp [*]
theorem round_distW_eq (w : Fq) : distW w = if both w < 4190208 then both w / 16 else both w / 16 - 523776 := by
  unfold distW kappa G
  split_ifs <;> omega
theorem round_near_iff (w : Fq) : kindW w ≠ .far ↔ both w ≤ 8191 ∨ 8372224 ≤ both w := by
  have h := round_both_range w
  have hd := round_distW_eq w
  unfold kindW
  split_ifs at hd ⊢ <;> simp <;> omega
/-- A representative in `[0, 2^23)` gives the value that is read in `[-1, q - 2]`. -/
theorem round_both_of {s : ℤ} {w : Fq} (h0 : 0 ≤ s) (h1 : s < 2 ^ 23) (hs : (s : Fq) = 4190208 - 16 * w) :
    both w = if s < 8380416 then s else s - 8380417 := by
  have h : ((((4190208 : Fq) - 16 * w).val : ℕ) : ℤ) = s % 8380417 := by rw [← hs, ZMod.val_intCast]; rfl
  unfold both
  simp only [h, q]
  split_ifs <;> omega

/-- The forms of step 3, in terms of `h' = H + t₀ - β`. -/
theorem round_step_three (x : Mid) (H : ℕ) (hH : H < 1024) (h0 : x.H0 = bit H 0) (he : x.eq = agree (bit H) 1 9)
    (hσ : x.eq = 1 → x.σ = bit H 9) (ht : x.t0 = 1 → H < 64) (h' : ℤ) (hh : h' = H + x.t0.val - x.β.val) (hp : 0 ≤ h') :
    (x.z = 1 ↔ h' = 1023) ∧ (x.flag = 1 ↔ h' = 0 ∨ h' = 1022 ∨ h' = 1023) ∧ (x.flag = 1 → (x.σ + x.j = 1 ↔ h' = 1022)) := by
  have ha := agree_bit H 1 8
  rw [show 1 + 8 = 9 from rfl, ← he] at ha
  obtain ⟨H0, e, σ, t0, β, l⟩ := x
  simp only [Mid.z, Mid.flag, Mid.g, Mid.j] at *
  subst hh h0
  rcases bit_cases e with rfl | rfl
  · have hn : ¬ (H / 2 ^ 1 % 2 ^ (8 + 1) = 0 ∨ H / 2 ^ 1 % 2 ^ (8 + 1) + 1 = 2 ^ (8 + 1)) := fun h => by
      have := ha.2 h; exact absurd this (by decide)
    have h1 := val_le_one t0
    have h2 := val_le_one β
    have h3 := (val_eq_one t0).1
    simp only [zero_mul, show ((0 : Bit) = 1) = False by decide, false_iff, false_imp_iff, and_true]
    by_cases c : t0.val = 1
    · have := ht (h3 c); omega
    · omega
  · have h4 : H = 0 ∨ H = 1 ∨ H = 1022 ∨ H = 1023 := by have := ha.1 rfl; omega
    have h5 := hσ rfl
    subst h5
    clear hσ he ha
    rcases h4 with rfl | rfl | rfl | rfl <;> revert t0 β <;> decide

theorem round_fits_of (x : Mid) (w : Fq) (H : ℕ) (hH : H < 1024) (h0 : x.H0 = bit H 0) (he : x.eq = agree (bit H) 1 9)
    (hσ : x.eq = 1 → x.σ = bit H 9) (ht : x.t0 = 1 → H < 64) (s : ℤ)
    (hs : s = 2 ^ 13 * (H + x.t0.val - x.β.val) + num 13 x.l) (s0 : 0 ≤ s) (s1 : s < 2 ^ 23)
    (hw : (s : Fq) = 4190208 - 16 * w) : x.Fits x.z w := by
  have hl := num_lt 13 x.l
  obtain ⟨h', hh⟩ : ∃ h' : ℤ, h' = H + x.t0.val - x.β.val := ⟨_, rfl⟩
  rw [← hh] at hs
  have hlo : 0 ≤ h' := by omega
  have hhi : h' ≤ 1023 := by omega
  obtain ⟨hz, hf, hside⟩ := round_step_three x H hH h0 he hσ ht h' hh hlo
  clear hh hσ ht he h0 hH
  have h4 := round_step_four x x.z
  have hn : num 13 x.l = num 4 x.l + 2 ^ 4 * num 9 fun i => x.l (4 + i) := num_add 4 9 x.l
  have hp : num 9 (x.pay x.z) = num 9 fun i => x.l (4 + i) := num_congr fun i hi => if_pos hi
  have p9 : x.pay x.z 9 = x.borrow x.z 4 := rfl
  have p10 : x.pay x.z 10 = x.σ + x.j := rfl
  have l4 := num_lt 4 x.l
  have l4' := num_lt 4 (x.w1 x.z)
  have z1 := val_le_one x.z
  have b1 := val_le_one (x.borrow x.z 4)
  have s1' := val_le_one (x.σ + x.j)
  rw [← val_eq_one] at hz
  have hb : both w = s - 8380417 * x.z.val := by
    rw [round_both_of s0 s1 hw]
    clear hf hside h4 hn
    split_ifs <;> omega
  have hnear : x.flag = 1 ↔ kindW w ≠ .far := by
    rw [hf, round_near_iff, hb, hs]
    clear hf hside h4 hn hb hs s0 s1 hw
    by_cases c : h' = 1023
    · rw [hz.2 c, c]; omega
    · have : x.z.val = 0 := by have := mt hz.1 c; omega
      rw [this]; clear hz
      constructor <;> intro h <;> omega
  have hzero : (∀ i < 9, x.pay x.z i = 0) ↔ num 9 (x.pay x.z) = 0 := by
    refine ⟨fun h => by rw [num_congr (y := bit 0) fun i hi => by rw [h i hi, bit_zero]; rfl, num_bit, Nat.zero_mod], fun h i hi => ?_⟩
    have := congrFun (bit_num 9 (x.pay x.z)) i
    rw [h, bit_zero, below, if_pos hi] at this
    exact this.symm
  refine ⟨?_, hnear, fun hk => ?_⟩
  · unfold top
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨512 * h' + (num 9 fun i => x.l (4 + i)) - (x.borrow x.z 4).val - 523776 * x.z.val, by
      rw [hb, hs, hn]; push_cast; linear_combination -h4⟩
  · have hf' := hf.1 (hnear.2 hk)
    have hs' := hside (hnear.2 hk)
    rw [round_kindW_lone, hzero, spot, hp, p9, p10, round_distW_eq, ← val_eq_one (x.borrow x.z 4), ← val_eq_zero (x.borrow x.z 4)]
    rw [← val_eq_one (x.σ + x.j)] at hs' ⊢
    clear hf hside hnear hzero hk hw hp p9 p10
    rw [hb, hs, hn]
    generalize (x.σ + x.j).val = sd at *
    generalize (x.borrow x.z 4).val = b4 at *
    generalize x.z.val = z at *
    generalize num 4 x.l = lo at *
    generalize num 4 (x.w1 x.z) = w1 at *
    generalize (num 9 fun i => x.l (4 + i)) = hi at *
    clear hb hs s0 s1
    rcases hf' with rfl | rfl | rfl
    · obtain rfl : z = 0 := by omega
      obtain rfl : sd = 0 := by omega
      rw [if_pos (by omega)]; omega
    · obtain rfl : z = 0 := by omega
      obtain rfl : sd = 1 := by omega
      rw [if_neg (by omega)]; omega
    · obtain rfl : z = 1 := by omega
      obtain rfl : sd = 0 := by omega
      rw [if_pos (by omega)]; omega

theorem rounding : Rounding := by
  refine ⟨fun k T w h2 h6 hQ hT => ?_, fun w => ?_⟩
  · obtain ⟨a, b, c, d, e⟩ := roundingSteps.1 k T h2 h6 hQ
    have hQ' : T / 2 ^ 23 < 64 := hQ.trans_le (Nat.pow_le_pow_right two_pos h6)
    have hD : T = 2 ^ 23 * (T / 2 ^ 23) + 2 ^ 13 * (T % 2 ^ 23 / 2 ^ 13) + T % 2 ^ 13 := by omega
    have hA : T % 2 ^ 23 / 2 ^ 13 < 1024 := by omega
    have hL : T % 2 ^ 13 < 8192 := by omega
    generalize firstSteps k (bit T) = x at *
    generalize T / 2 ^ 23 = Q at *
    generalize T % 2 ^ 23 / 2 ^ 13 = A at *
    generalize T % 2 ^ 13 = L at *
    have ht : x.t0.val = (A + Q) / 2 ^ 10 % 2 := by rw [a, val_bit]
    have ht' : (A + Q) % 2 ^ 10 + 1024 * x.t0.val = A + Q := by omega
    have m (i : ℕ) (hi : i < 10) : bit (A + Q) i = bit ((A + Q) % 2 ^ 10) i := (bit_mod_of_lt _ hi).symm
    have hl := num_lt 13 x.l
    have hβ := val_le_one x.β
    have h0 := val_le_one x.t0
    have hm : (A + Q) % 2 ^ 10 < 1024 := by omega
    have b' := b.trans (m 0 (by omega))
    have c' := c.trans (agree_congr fun i _ hi => m i (by omega))
    have d' := fun h => (d h).trans (m 9 (by omega))
    clear m a b c d ht hQ
    generalize (A + Q) % 2 ^ 10 = H at *
    refine round_fits_of x w H hm b' c' d' (fun h => by rw [← val_eq_one] at h; omega) (T - 8380417 * (Q + x.t0.val))
      (by omega) ?_ ?_ ?_
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h0 with h | h <;> rw [h] at ht' ⊢ <;> omega
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h0 with h | h <;> rw [h] at ht' ⊢ <;> omega
    · rw [← hT]
      have hq : (8380417 : Fq) = 0 := by exact_mod_cast ZMod.natCast_self 8380417
      push_cast
      rw [hq]; ring
  · have := round_both_range w
    rw [round_near_iff]
    simp only [q]
    omega

theorem roundingOne : RoundingOne := by
  intro V r w hV hr hw
  have hr' : r < 8380417 := hr
  set T := V + (r + 8191) with hT
  set x := firstStepsOne (bit T)
  have m (i : ℕ) (hi : i < 10) : bit T (13 + i) = bit (T % 2 ^ 23 / 2 ^ 13) i := by
    rw [bit_div, bit_mod_of_lt _ (by omega)]
  have ht : (bit T 23).val = T / 2 ^ 23 % 2 := val_bit T 23
  have hr := num_ripple 13 (bit T) 0 (1 + bit T 23)
  rw [num_bit, val_one_add, ← bit_zero, num_bit, bit_zero] at hr
  have hβ : ∀ t c : Bit, ((1 + t + c).val : ℤ) = 1 - t.val - c.val + 2 * (t * c).val ∧ (t * c).val ≤ t.val ∧
      (t * c).val ≤ c.val ∧ t.val + c.val ≤ 1 + (t * c).val := by decide
  have hb := hβ (bit T 23) (carry (bit T) 0 (1 + bit T 23) 13)
  have hl := num_lt 13 (add (bit T) 0 (1 + bit T 23))
  have hc := val_le_one (carry (bit T) 0 (1 + bit T 23) 13)
  refine round_fits_of x w (T % 2 ^ 23 / 2 ^ 13) (by omega) (m 0 (by omega)) ?_ (fun _ => m 9 (by omega))
    (fun h => absurd h (show (0 : Bit) ≠ 1 by decide)) (V + r - 8380417 * (T / 2 ^ 23 : ℕ)) ?_ (by omega) (by omega) ?_
  · show agree (bit T) 14 22 = _
    rw [show 22 = 14 + 8 from rfl, show 9 = 1 + 8 from rfl, agree_shift, agree_shift]
    exact agree_congr fun i _ hi => by rw [← m _ (by omega), ← add_assoc]
  · show _ = 2 ^ 13 * (_ + (((0 : Bit).val : ℕ) : ℤ) - ((1 + bit T 23 + carry (bit T) 0 (1 + bit T 23) 13).val : ℕ)) +
      (num 13 (add (bit T) 0 (1 + bit T 23)) : ℕ)
    rw [ZMod.val_zero]
    have hD : T = 2 ^ 23 * (T / 2 ^ 23) + 2 ^ 13 * (T % 2 ^ 23 / 2 ^ 13) + T % 2 ^ 13 := by omega
    have hL : T % 2 ^ 13 < 8192 := by omega
    have hQ : T / 2 ^ 23 ≤ 1 := by omega
    rw [Nat.mod_eq_of_lt (by omega)] at ht
    generalize T / 2 ^ 23 = Q at *
    generalize T % 2 ^ 23 / 2 ^ 13 = A at *
    generalize T % 2 ^ 13 = L at *
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hQ with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h | h <;> rw [ht, h] at hr hb <;> omega
  · rw [← hw]
    have hq : (8380417 : Fq) = 0 := by exact_mod_cast ZMod.natCast_self 8380417
    push_cast
    rw [hq]; ring
end ExactSeeds.Proof
