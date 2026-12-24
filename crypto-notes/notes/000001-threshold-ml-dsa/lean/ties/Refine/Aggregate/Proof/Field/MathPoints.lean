import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Statement.FieldInstances
import Refine.Aggregate.Proof.Std

namespace Refine.Aggregate.Math.Field

open Aggregate.Iop Aggregate.Iop.Fields

theorem cb_top : cb 63 = word 0x9dc338f8399031b4 := rfl

theorem cb_step {i : ℕ} (h1 : 1 ≤ i) (h : i < 64) : cb (i - 1) = cb i * cb i + cb i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← cb_succ (by omega), pow_two]

theorem chain_words : (chainW 63 0x9dc338f8399031b4).all (· < 2 ^ 64) = true ∧
    (chainW 63 0x9dc338f8399031b4).getD 61 0 = 0xa181e7d66f5ff794 ∧
    (chainW 63 0x9dc338f8399031b4).getD 60 0 = 0x5db84357ce785d08 := by decide +kernel

theorem cb_words : cb 0 = word 1 ∧ cb 1 = word 0x19c9369f278adc02 ∧
    cb 2 = word 0xa181e7d66f5ff794 ∧ cb 3 = word 0x5db84357ce785d08 ∧
    cb 8 = word 0x4087b8cbb37a32ec :=
  ⟨by rw [cb_eq, chain_facts.2.2.1], points.2.1, by rw [cb_eq, chain_words.2.1],
    by rw [cb_eq, chain_words.2.2], points.2.2.1⟩

theorem cm_zero : cm 0 = 0 := by simp [cm]

theorem cm_two_pow {t : ℕ} (h : t < 64) : cm (2 ^ t) = cb t := by
  rw [cm, Finset.sum_eq_single t]
  · simp
  · intro b _ hb
    rw [Nat.testBit_two_pow_of_ne (Ne.symm hb)]; simp
  · intro hn; exact absurd (Finset.mem_range.2 h) hn

def Lowest (x t : ℕ) : Prop := x.testBit t = true ∧ ∀ j < t, x.testBit j = false

theorem Lowest.lt {x t n : ℕ} (h : Lowest x t) (hx : x < 2 ^ n) : t < n := by
  by_contra hn
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
    (Nat.le_of_not_lt hn)))
  rw [h.1] at this; cases this

theorem Lowest.split {x t : ℕ} (h : Lowest x t) : ∃ m, x = 2 ^ (t + 1) * m + 2 ^ t := by
  refine ⟨x / 2 ^ (t + 1), ?_⟩
  have hm : x % 2 ^ (t + 1) = 2 ^ t := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy j t with hj | hj | hj
    · rw [h.2 j hj]; simp; omega
    · subst hj; simp [h.1]
    · simp [show ¬ j < t + 1 by omega, show ¬ t = j by omega]
  rw [← hm, Nat.div_add_mod]

theorem Lowest.clear {x t : ℕ} (h : Lowest x t) : x &&& (x - 1) = x ^^^ 2 ^ t := by
  obtain ⟨m, hm⟩ := h.split
  have hp : 0 < 2 ^ t := Nat.two_pow_pos t
  have hlt : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1 : x - 1 = 2 ^ (t + 1) * m + (2 ^ t - 1) := by omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_xor, h1, Nat.testBit_two_pow_mul_add _ (by omega),
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  rcases lt_trichotomy j t with hj | hj | hj
  · rw [h.2 j hj]; simp; omega
  · subst hj; simp [h.1]
  · rw [if_neg (by omega), hm, Nat.testBit_two_pow_mul_add _ hlt, if_neg (by omega)]
    simp [show ¬ t = j by omega]

theorem clear_lt {x : ℕ} (h : x ≠ 0) : x &&& (x - 1) < x :=
  lt_of_le_of_lt Nat.and_le_right (by omega)

theorem cm_lowest {x t : ℕ} (hx : x < 2 ^ 64) (h : Lowest x t) :
    cm x = cb t + cm (x &&& (x - 1)) := by
  rw [h.clear, cm_xor, cm_two_pow (h.lt hx), add_comm (cm x), ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add]

theorem lowBit_lowest {w x : ℕ} (h0 : x ≠ 0) (hx : x < 2 ^ w) : Lowest x (core.num.lowBit w x) := by
  rw [core.num.lowBit]
  cases h : (List.range w).find? x.testBit with
  | none =>
    refine absurd (Nat.eq_of_testBit_eq fun j => ?_) h0
    rw [Nat.zero_testBit]
    by_cases hj : j < w
    · simpa using List.find?_eq_none.1 h j (List.mem_range.2 hj)
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
  | some t =>
    have h' := List.find?_range_eq_some.1 h
    exact ⟨h'.1, fun j hj => by simpa using h'.2.2 j hj⟩

theorem lowBit_lt {x : ℕ} (h0 : x ≠ 0) (hx : x < 2 ^ 64) : core.num.lowBit 64 x < 64 :=
  (lowBit_lowest h0 hx).lt hx

theorem cm_lowBit {x : ℕ} (h0 : x ≠ 0) (hx : x < 2 ^ 64) :
    cm x = cb (core.num.lowBit 64 x) + cm (x &&& (x - 1)) := cm_lowest hx (lowBit_lowest h0 hx)

def maskN (bits : ℕ) : ℕ := if bits ≥ 64 then 2 ^ 64 - 1 else (1 <<< bits) % 2 ^ 64 - 1

theorem maskN_lt {bits : ℕ} (h : bits < 64) : maskN bits = 2 ^ bits - 1 := by
  rw [maskN, if_neg (by omega), Nat.one_shiftLeft,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]

theorem one_le_shift {bits : ℕ} (h : bits < 64) : 1 ≤ (1 <<< bits) % 2 ^ 64 := by
  rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]
  exact Nat.one_le_two_pow

theorem and_63 (g : ℕ) : g &&& 63 = g % 64 := Nat.and_two_pow_sub_one_eq_mod g 6

theorem and_255 (g : ℕ) : g &&& 255 = g % 256 := Nat.and_two_pow_sub_one_eq_mod g 8

def passesN (w grind : ℕ) : Prop :=
  w &&& maskN (grind &&& 63) = 0 ∧ (grind >>> 6 = 0 ∨ (grind >>> 6 < 8 ∧
    (w >>> (grind &&& 63)) &&& 255 < [256, 234, 215, 197, 181, 165, 152, 139].getD (grind >>> 6) 0))

theorem passesN_iff (w grind : ℕ) : passesN w grind ↔ passes grind w := by
  rw [passesN, passes, and_63, and_255, maskN_lt (Nat.mod_lt _ (by norm_num)),
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, eighths,
    show (2 : ℕ) ^ 6 = 64 from rfl]
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro (h | h)
    · rw [h]; exact Nat.mod_lt _ (by norm_num)
    · exact h.2
  · refine Or.inr ⟨?_, h⟩
    by_contra h8
    rw [List.getD_eq_default _ _ (by simpa using h8)] at h
    omega

def leadingN (w x : ℕ) : ℕ := if x = 0 then w else w - Nat.log 2 x - 1

theorem leadingN_le (w x : ℕ) : leadingN w x ≤ w := by
  rw [leadingN]; split_ifs <;> omega

def powGrindN (deg : ℕ) : ℕ := 32 - leadingN 32 (deg - 1) + 14

theorem powGrindN_eq {deg : ℕ} (h : deg < 2 ^ 32) : powGrindN deg = powG deg := by
  rw [powGrindN, powG, leadingN]
  split_ifs with h0
  · rw [Nat.clog_of_right_le_one (by omega)]
  · have hl : Nat.log 2 (deg - 1) < 32 := Nat.log_lt_of_lt_pow h0 (by omega)
    have hc : Nat.clog 2 deg = Nat.log 2 (deg - 1) + 1 := by
      apply le_antisymm
      · rw [Nat.clog_le_iff_le_pow (by norm_num)]
        have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (deg - 1)
        omega
      · rw [Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt (by norm_num)]
        have := Nat.pow_log_le_self 2 h0
        omega
    omega

def nonceWidthN (grind : ℕ) : ℕ := grind % 64 + if grind < 64 then 5 else 6

end Refine.Aggregate.Math.Field
