import NistP.Small.Aeneas.Portable.Loops
import NistP.Small.Aeneas.Inverse.Steps
/-! # four and digits -/
namespace NistP.Small.Aeneas.Port
open _root_.Aeneas _root_.Aeneas.Std WP fastp

/-- The 15 bits from 16·q on. -/
def lane (x q : ℕ) : ℕ := x / 2 ^ (16 * q) % 2 ^ 15

theorem lane_bit (x q b : ℕ) : (lane x q).testBit b = (decide (b < 15) && x.testBit (16 * q + b)) := by
  rw [lane, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

theorem spread : ∀ x < 16, ∀ b < 64, (x * 35185445863425 &&& 281479271743489).testBit b = (b % 16 == 0 && x.testBit (b / 16)) := by decide +kernel

theorem high_bit (x : U64) {b} (h : 64 ≤ b) : x.val.testBit b = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by scalar_tac) (Nat.pow_le_pow_right two_pos h))

theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]

theorem tooth_bit (l : List U64) (p k : ℕ) (hk : k < 4) (h : p + k < 576) :
    ((l[p / 64]!).val >>> (p % 64) ||| ((l[min (p / 64 + 1) 8]!).val <<< 1 % 2 ^ 64) <<< (63 - p % 64) % 2 ^ 64).testBit k = (num l).testBit (p + k) := by
  simp only [testBit_num, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases c : p % 64 + k < 64
  · rw [show (p + k) / 64 = p / 64 by omega, show (p + k) % 64 = p % 64 + k by omega]
    by_cases d : 63 - p % 64 ≤ k
    · simp [show ¬ 1 ≤ k - (63 - p % 64) by omega]
    · simp [d]
  · rw [high_bit _ (by omega), show (p + k) / 64 = min (p / 64 + 1) 8 by omega, show (p + k) % 64 = k - (63 - p % 64) - 1 by omega]
    simp [show k < 64 by omega, show 63 - p % 64 ≤ k by omega, show 1 ≤ k - (63 - p % 64) by omega, show k - (63 - p % 64) < 64 by omega]

theorem signs_spec (u : Nine) (c top j n : Usize) (hn : n.val ≤ 14) (ht : n.val ≤ top.val + 1) (hj : j.val < c.val) (h : c.val * (top.val + 1) ≤ 576) :
    machine.four_loop0 ⟨0#usize, n⟩ u c top j 0#u64 ⦃ s => ∀ k < 4, j.val + k < c.val → ∀ r < n.val,
      s.val.testBit (16 * k + r) = (num u.val).testBit (c.val * (top.val + 1 - n.val + r) + (j.val + k)) ⦄ := by
  unfold machine.four_loop0
  apply for_spec _ fun v (s : U64) => (∀ b, v ≤ b % 16 → s.val.testBit b = false) ∧ ∀ k < 4, j.val + k < c.val → ∀ r < v,
    s.val.testBit (16 * k + r) = (num u.val).testBit (c.val * (top.val + 1 - v + r) + (j.val + k))
  · rintro v _ s hv - e ⟨h0, h1⟩
    simp only [machine.four_loop0.body, e, bind_tc_ok]
    have le : c.val * (top.val - v.val) + c.val ≤ 576 := le_trans (by rw [Nat.mul_add_one]; gcongr; omega) h
    step*
    all_goals have lt : i13.val < 16 := by rw [i13_post, UScalar.val_and]; exact Nat.and_lt_two_pow _ (n := 4) (by decide)
    · scalar_tac
    have bit (b) (hb : b < 64) : signs1.val.testBit b = ((decide (1 ≤ b) && s.val.testBit (b - 1)) || (b % 16 == 0 && i13.val.testBit (b / 16))) := by
      rw [signs1_post, UScalar.val_or, i15_post, UScalar.val_and, i14_post, Nat.testBit_or, i12_post, size64, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      simp only [hb, decide_true, Bool.true_and]
      exact congrArg _ (spread _ lt b hb)
    refine ⟨_, rfl, fun b hb => ?_, fun k hk hc r hr => ?_⟩
    · rcases Nat.lt_or_ge b 64 with c | c
      · rw [bit b c, h0 (b - 1) (by omega)]; simp; omega
      · exact high_bit _ c
    · rw [bit _ (by omega)]
      rcases r with _ | r
      · have e7 : i7.val = min (place.val / 64 + 1) 8 := by rw [i7_post, ← i2_post, ← i6_post]; scalar_tac
        have t := tooth_bit u.val place.val k hk (by rw [← i_post] at le; omega)
        rw [← e7, ← i2_post, ← i4_post, getElem!_pos u.val i2.val (by scalar_tac), getElem!_pos u.val i7.val (by scalar_tac), ← i3_post, ← i8_post, ← size64,
          ← i9_post, ← i10_post, ← i11_post, ← i5_post, ← UScalar.val_or, ← tooth_post] at t
        have z : (decide (1 ≤ 16 * k + 0) && s.val.testBit (16 * k + 0 - 1)) = false := by
          rcases k with _ | k
          · rfl
          · rw [h0 _ (by omega)]; simp
        rw [z, show (16 * k + 0) / 16 = k by omega, i13_post, UScalar.val_and, Nat.testBit_and, t, show top.val + 1 - (v.val + 1) + 0 = i.val by omega, ← i1_post, ← Nat.add_assoc, ← place_post]
        have : Nat.testBit 15 k = true := by interval_cases k <;> rfl
        simp [this]
      · rw [show 16 * k + (r + 1) - 1 = 16 * k + r by omega, h1 k hk hc r (by omega), show top.val + 1 - (v.val + 1) + (r + 1) = top.val + 1 - v.val + r by omega]
        simp [show (r + 1) % 16 ≠ 0 by omega, show 1 ≤ 16 * k + (r + 1) by omega]
  · rintro s _ e h
    simp only [machine.four_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h.2⟩
  · exact ⟨by simp, by simp⟩

/-- A digit from the bits of its teeth. -/
def digitFrom (t s : ℕ) : ℕ := if s.testBit t then 2 * (s % 2 ^ t) else 2 * (2 ^ t - 1 - s % 2 ^ t) + 1

theorem digit_val {t a : ℕ} (ht : t ≤ 13) :
    (((a ^^^ if a.testBit t then 0 else ones) &&& (2 ^ t - 1)) <<< 1 % 2 ^ 64 ||| if a.testBit t then 0 else 1) = digitFrom t a ∧ digitFrom t a < 2 ^ 15 := by
  have p : 0 < 2 ^ t ∧ 2 ^ t ≤ 2 ^ 13 := ⟨by positivity, Nat.pow_le_pow_right two_pos ht⟩
  have lt := Nat.mod_lt a p.1
  have e : (a ^^^ if a.testBit t then 0 else ones) &&& (2 ^ t - 1) = if a.testBit t then a % 2 ^ t else 2 ^ t - 1 - a % 2 ^ t := by
    split
    · rw [Nat.xor_zero, Nat.and_two_pow_sub_one_eq_mod]
    · refine Nat.eq_of_testBit_eq fun b => ?_
      rw [Nat.sub_sub, Nat.add_comm 1, Nat.testBit_two_pow_sub_succ lt, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor, ones,
        Nat.testBit_two_pow_sub_one]
      by_cases c : b < t
      · simp [c, show b < 64 by omega]
      · simp [c]
  rw [e, show digitFrom t a = 2 * (if a.testBit t then a % 2 ^ t else 2 ^ t - 1 - a % 2 ^ t) + if a.testBit t then 0 else 1 by unfold digitFrom; split <;> rfl]
  generalize hy : (if a.testBit t then a % 2 ^ t else 2 ^ t - 1 - a % 2 ^ t) = y
  have : y < 2 ^ 13 := by rw [← hy]; split <;> omega
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), ← Nat.shiftLeft_add_eq_or_of_lt (by split <;> decide), Nat.shiftLeft_eq, Nat.mul_comm, pow_one]
  exact ⟨rfl, by split <;> omega⟩

theorem lane_or {x y k q : ℕ} (hy : y < 2 ^ 16) (hq : q < 4) : lane (x ||| y <<< (16 * k) % 2 ^ 64) q = lane x q ||| if q = k then y % 2 ^ 15 else 0 := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  simp only [lane_bit, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases c : b < 15
  · rcases Nat.lt_trichotomy q k with d | rfl | d
    · simp [c, d.ne, show ¬ 16 * k ≤ 16 * q + b by omega]
    · rw [if_pos rfl, Nat.testBit_mod_two_pow]; simp [c, show 16 * q + b < 64 by omega]
    · simp [c, d.ne', Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right two_pos (show 16 ≤ 16 * q + b - 16 * k by omega)))]
  · split
    · rw [Nat.testBit_mod_two_pow]; simp [c]
    · simp [c]

theorem lane_shift (x k : ℕ) : lane (x >>> 16) k = lane x (k + 1) := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  rw [lane_bit, lane_bit, Nat.testBit_shiftRight, show 16 + (16 * k + b) = 16 * (k + 1) + b by omega]

theorem lane_low (x k q : ℕ) : lane (x % 2 ^ (16 * k)) q = if q < k then lane x q else 0 := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  split <;> by_cases c : b < 15 <;> simp [lane_bit, Nat.testBit_mod_two_pow, c] <;> omega

theorem pack_spec (high s : U64) (t : ℕ) (ht : t ≤ 13) (hh : high.val = 2 ^ t) :
    machine.four_loop1 ⟨0#i32, 4#i32⟩ high s 9223512776490647552#u64 ⦃ x => ∀ k < 4, lane x.val k = digitFrom t (s.val >>> (16 * k)) ⦄ := by
  unfold machine.four_loop1
  apply loop.spec_decr_nat (fun y => (4 - y.1.start.val).toNat) fun y => ∃ k : ℕ, k ≤ 4 ∧ y.1.start.val = (k : ℤ) ∧ y.1.end = 4#i32 ∧ y.2.1.val = s.val >>> (16 * k) ∧
    ∀ q < 4, lane y.2.2.val q = if q < k then digitFrom t (s.val >>> (16 * q)) else 0
  · rintro ⟨r, a, x⟩ ⟨k, hk, e0, e1, h0, h1⟩
    simp only at e0 e1 h0 h1
    unfold machine.four_loop1.body
    step as ⟨o, r', g, g2⟩
    split at g
    · obtain ⟨rfl, g1⟩ := g
      have k4 : k < 4 := by scalar_tac
      have p : 0 < 2 ^ t ∧ 2 ^ t ≤ 2 ^ 13 := ⟨by positivity, Nat.pow_le_pow_right two_pos ht⟩
      simp only
      step*
      all_goals
        have e : minus.val = if a.val.testBit t then 0 else 1 := by
          have : i.val = (a.val.testBit t).toNat * 2 ^ t := by rw [i_post, UScalar.val_and, hh, Nat.and_two_pow]
          rw [minus_post, i2_post, i1_post, top_pred _ (by have := Bool.toNat_le (a.val.testBit t); nlinarith), this]
          cases a.val.testBit t <;> simp
      · split at e <;> omega
      obtain ⟨v, lt⟩ := digit_val (a := a.val) ht
      have e3 : i3.val = if a.val.testBit t then 0 else ones := by rw [i3_post, e]; cases a.val.testBit t <;> rfl
      rw [← e, ← e3, ← hh, ← i5_post, ← UScalar.val_xor, ← i4_post, ← UScalar.val_and, ← i6_post, ← size64, ← i7_post, ← UScalar.val_or, ← i8_post] at v
      refine ⟨⟨k + 1, k4, by omega, g2.trans e1, by rw [signs1_post, h0, ← Nat.shiftRight_add]; rfl, fun q hq => ?_⟩, by omega⟩
      have e9 : i9.val.toNat = 16 * k := by omega
      rw [digits1_post, UScalar.val_or, i10_post, e9, size64, lane_or (by omega) hq, h1 q hq, v, Nat.mod_eq_of_lt lt, h0]
      rcases Nat.lt_trichotomy q k with d | rfl | d
      · simp [d, d.ne, Nat.lt_succ_of_lt d]
      · simp
      · simp [d.ne', Nat.not_lt.2 d.le, Nat.not_lt.2 (Nat.succ_le_of_lt d)]
    · subst g
      obtain rfl : k = 4 := by scalar_tac
      exact (spec_ok _).2 fun q hq => (h1 q hq).trans (if_pos hq)
  · exact ⟨0, by decide, rfl, rfl, rfl, fun q hq => by interval_cases q <;> simp [lane]⟩

theorem index_eq (c u j s : ℕ) : ∀ t lo, (∀ r < t, s.testBit r = u.testBit (c * (lo + r) + j)) → SmallBase.Shape.index ⟨c, 0, 0, 0, 0⟩ u j lo t = s % 2 ^ t := by
  intro t
  induction t generalizing s with
  | zero => intros; simp [SmallBase.Shape.index, Nat.mod_one]
  | succ t ih =>
    intro lo h
    rw [SmallBase.Shape.index, ih (s / 2) (lo + 1) fun r hr => by rw [← Nat.testBit_succ, h _ (by omega), Nat.add_assoc lo, Nat.add_comm 1], pow_succ', Nat.mod_mul,
      ← Nat.add_zero lo, ← h 0 (by omega), Nat.toNat_testBit]
    simp

theorem four_spec (u : Nine) (c lo top j : Usize) (h2 : lo.val ≤ top.val) (h3 : top.val ≤ lo.val + 13) (hj : j.val < c.val) (h : c.val * (top.val + 1) ≤ 576) :
    machine.four u c lo top j ⦃ x => ∀ k < 4, j.val + k < c.val → lane x.val k = digitAt c.val lo.val top.val (num u.val) (j.val + k) ⦄ := by
  unfold machine.four
  have : top.val + 1 ≤ 576 ∧ c.val ≤ 576 := ⟨le_trans (Nat.le_mul_of_pos_left _ (by omega)) h, le_trans (Nat.le_mul_of_pos_right _ (by omega)) h⟩
  step as ⟨i, hi⟩
  step as ⟨high, hh⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2'⟩
  step with signs_spec as ⟨s, hs⟩
  have p : 2 ^ i.val ≤ 2 ^ 13 := Nat.pow_le_pow_right two_pos (by omega)
  apply spec_mono (pack_spec high s i.val (by omega) (by rw [hh, size64, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by omega)]))
  intro x hx k hk hc
  have b (r) (hr : r ≤ i.val) : (s.val >>> (16 * k)).testBit r = (num u.val).testBit (c.val * (lo.val + r) + (j.val + k)) := by
    rw [Nat.testBit_shiftRight, hs k hk hc r (by omega), show top.val + 1 - i2.val = lo.val by omega]
  rw [hx k hk, digitFrom, digitAt, ← hi, index_eq _ _ _ _ _ _ fun r hr => b r hr.le, b _ le_rfl, show lo.val + i.val = top.val by omega]

theorem digits_spec (m : machine.Memory) (d n lo top : Usize) (u : Nine) (h0 : 0 < n.val) (h1 : d.val + n.val ≤ 216) (h2 : lo.val ≤ top.val) (h3 : top.val ≤ lo.val + 13)
    (h4 : n.val * (top.val + 1) ≤ 576) : machine.digits m d u n lo top ⦃ m' => (∀ j < n.val, digitOf m'.val (d.val + j) = digitAt n.val lo.val top.val (num u.val) j) ∧
      (∀ i, i < d.val ∨ d.val + n.val + 3 ≤ i → digitOf m'.val i = digitOf m.val i) ∧ ∀ c, c < 250 ∨ 304 ≤ c → m'.val[c]? = m.val[c]? ⦄ := by
  unfold machine.digits machine.digits_loop
  apply for_spec _ fun j (y : machine.Memory × U64) => (j % 4 ≠ 0 → ∀ k, j % 4 + k < 4 → j + k < n.val → lane y.2.val k = digitAt n.val lo.val top.val (num u.val) (j + k)) ∧
    (∀ i < d.val + j, digitOf y.1.val i = if i < d.val then digitOf m.val i else digitAt n.val lo.val top.val (num u.val) (i - d.val)) ∧
    ∀ c, c < 250 ∨ 1000 + d.val + j ≤ 4 * c → y.1.val[c]? = m.val[c]?
  · rintro j _ ⟨a, x⟩ hj - e ⟨g0, g1, g2⟩
    simp only [machine.digits_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    have first : (if i = 0#usize then machine.four u n lo top j else .ok x) ⦃ y => ∀ k, j.val % 4 + k < 4 → j.val + k < n.val →
        lane y.val k = digitAt n.val lo.val top.val (num u.val) (j.val + k) ⦄ := by
      split
      · exact spec_mono (four_spec u n lo top j h2 h3 hj h4) fun y hy k hk => hy k (by omega)
      · exact (spec_ok _).2 (g0 (by scalar_tac))
    step with first as ⟨y, hy⟩
    simp only [machine.DIGITS_AT, machine.SLOT, machine.SLOTS]
    step*
    all_goals
      have e6 : i6.val = 2 ^ (16 * ((d.val + j.val) % 4)) := by
        rw [i6_post, size64, Nat.one_shiftLeft, shift_post, i5_post, i1_post, Nat.mul_comm, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two (by omega))]
    · rw [e6]; exact Nat.one_le_two_pow
    have e4 : i4.val = 250 + (d.val + j.val) / 4 := by omega
    have other (c) (h : c ≠ i4.val) : (index_mut_back word1).val[c]? = a.val[c]? := by simp [index_mut_back_post, List.getElem?_set_ne h.symm]
    have w (q) (hq : q < 4) : lane word1.val q = if q < (d.val + j.val) % 4 then lane word.val q else if q = (d.val + j.val) % 4 then lane y.val 0 else 0 := by
      have e9 : i9.val = y.val % 2 ^ 16 := by rw [i9_post, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16
      rw [word1_post, UScalar.val_or, i10_post, shift_post, i5_post, i1_post, Nat.mul_comm, size64, lane_or (by omega) hq, i8_post, UScalar.val_and, i7_post, e6,
        Nat.and_two_pow_sub_one_eq_mod, lane_low, e9]
      split
      · rw [if_neg (by omega), Nat.or_zero]
      · simp [lane]
    refine ⟨_, rfl, fun h k hk hc => ?_, fun i hi => ?_, fun c hc => (other c (by omega)).trans (g2 c (by omega))⟩
    · simp only; rw [x2_post, lane_shift, hy (k + 1) (by omega) (by omega), Nat.add_assoc, Nat.add_comm 1]
    · by_cases c : 250 + i / 4 = i4.val
      · have : digitOf (index_mut_back word1).val i = lane word1.val (i % 4) := by
          simp [digitOf, lane, index_mut_back_post, c, List.getElem?_set_self (show i4.val < a.val.length by scalar_tac)]
        simp only; rw [this, w _ (by omega)]
        split
        · rw [← g1 i (by omega), digitOf, c, getElem!_pos a.val i4.val (by scalar_tac), word_post]; rfl
        · rw [if_pos (by omega), if_neg (by omega), hy 0 (by omega) (by omega), show i - d.val = j.val + 0 by omega]
      · rw [← g1 i (by omega)]; simp only [digitOf, List.getElem!_eq_getElem?_getD, other _ c]
  · rintro ⟨a, x⟩ _ e ⟨-, g1, g2⟩
    simp only [machine.digits_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, fun j hj => by simpa using g1 (d.val + j) (by omega), fun i hi => ?_, fun c hc => g2 c (by omega)⟩
    rcases hi with hi | hi
    · exact (g1 i (by omega)).trans (if_pos hi)
    · simp only [digitOf, List.getElem!_eq_getElem?_getD, g2 (250 + i / 4) (by omega)]
  · exact ⟨by simp, fun i hi => (if_pos hi).symm, fun _ _ => rfl⟩

end NistP.Small.Aeneas.Port
