import Rime.Counted.Kept.Proof.Plan
import Rime.Counted.Kept.Proof.Typed.Code
noncomputable section
set_option exponentiation.threshold 4000
namespace Rime.Counted.Kept.Typed
open Classical Rime.Counted
variable {X B P S N a w k n p j D : ℕ}

theorem bit_high (h : X < 2 ^ P) (e : P ≤ j) : X.testBit j = false := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos e))
theorem div_split (h : X < 2 ^ P) : (X + 2 ^ P * B) / 2 ^ a = X / 2 ^ a + 2 ^ P * B / 2 ^ a := by
  rcases le_total a P with c | c
  · exact Nat.add_div_of_dvd_left ((pow_dvd_pow 2 c).mul_right B)
  · rw [Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right two_pos c)), Nat.zero_add]
    refine Nat.eq_of_testBit_eq fun i => ?_
    simp only [Nat.testBit_div_two_pow, add_comm X, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_two_pow_mul]
    rw [if_neg (by omega), decide_eq_true (by omega), Bool.true_and]
theorem window_step {M : ℕ} (h : X < 2 ^ (8 * M)) :
    (slice X a w + B * 2 ^ (8 * w) / 2 ^ (8 * (a + w - M)) % 2 ^ (8 * w)) % 2 ^ (8 * w) = slice (X + 2 ^ (8 * M) * B) a w := by
  have : B * 2 ^ (8 * w) / 2 ^ (8 * (a + w - M)) % 2 ^ (8 * w) = 2 ^ (8 * M) * B / 2 ^ (8 * a) % 2 ^ (8 * w) := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_mul, Nat.testBit_mul_two_pow]
    by_cases c : i < 8 * w
    · by_cases d : 8 * M ≤ i + 8 * a
      · rw [decide_eq_true (show 8 * w ≤ _ by omega), decide_eq_true d]; congr 3; omega
      · rw [decide_eq_false (show ¬ 8 * w ≤ _ by omega), decide_eq_false d]; rfl
    · simp only [c, decide_false, Bool.false_and]
  rw [this, slice, slice, div_split h, ← Nat.add_mod]

def field (p j : ℕ) : ℕ := p / 2 ^ (23 * j) % 2 ^ 23
def Good (p : ℕ) : Prop := ∀ j, field p j < 8380417
theorem field_low (h : 23 * j + 23 ≤ D) : field (p % 2 ^ D) j = field p j := Nat.eq_of_testBit_eq fun i => by
  simp only [field, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases c : i < 23
  · rw [decide_eq_true (show _ < D by omega), Bool.true_and]
  · simp only [c, decide_false, Bool.false_and]
theorem field_shift : field (p / 2 ^ (23 * n)) j = field p (n + j) := by rw [field, field, Nat.div_div_eq_div_mul, ← pow_add, mul_add]
theorem field_short (h : p < 2 ^ D) (e : D ≤ 23 * j + 22) : field p j < 8380417 :=
  (Nat.mod_le ..).trans_lt ((Nat.div_lt_of_lt_mul (k := 2 ^ 22) (h.trans_le (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos e))).trans (by decide))
theorem below_add {n' : ℕ} : (∀ j < n + n', field p j < 8380417) ↔ (∀ j < n, field (p % 2 ^ (23 * n)) j < 8380417) ∧ ∀ j < n', field (p / 2 ^ (23 * n)) j < 8380417 := by
  refine ⟨fun h => ⟨fun j l => ?_, fun j l => field_shift ▸ h _ (by omega)⟩, fun h j l => ?_⟩
  · rw [field_low (by omega)]; exact h j (by omega)
  · by_cases c : j < n
    · rw [← field_low (D := 23 * n) (by omega)]; exact h.1 j c
    · have := h.2 (j - n) (by omega); rwa [field_shift, show n + (j - n) = j by omega] at this
theorem under_iff : ∀ k p, under23 k p ↔ ∀ j < 2 ^ k, field p j < 8380417
  | 0, p => by simp [under23, field]
  | k + 1, p => by rw [under23, under_iff k, under_iff k, pow_succ, mul_two, below_add]
theorem good_iff (h : p < 2 ^ D) (e : D ≤ 23 * n + 22) : Good p ↔ ∀ j < n, field p j < 8380417 :=
  ⟨fun g j _ => g j, fun g j => if c : j < n then g j c else field_short h (by omega)⟩
theorem good_split : Good p ↔ Good (p % 2 ^ D) ∧ Good (p / 2 ^ (23 * (D / 23))) := by
  rw [good_iff (Nat.mod_lt p (Nat.two_pow_pos D)) (n := D / 23) (by omega)]
  refine ⟨fun h => ⟨fun j l => ?_, fun j => field_shift ▸ h _⟩, fun h j => ?_⟩
  · rw [field_low (by omega)]; exact h j
  · by_cases c : j < D / 23
    · rw [← field_low (D := D) (by omega)]; exact h.1 j c
    · have := h.2 (j - D / 23); rwa [field_shift, show D / 23 + (j - D / 23) = j by omega] at this
theorem good_short (h : p < 2 ^ 1110) : Good p ↔ under23 5 (p % 2 ^ 736) ∧ under23 4 (p / 2 ^ 736 % 2 ^ 368) := by
  rw [good_iff h (n := 32 + 16) (by decide), below_add, under_iff, under_iff]
  exact and_congr_right' (forall₂_congr fun j l => by rw [field_low (by omega)])
theorem good_zero : Good 0 := fun j => by simp [field]
theorem top_add : X * 2 ^ 22 / 2 ^ P + B * 2 ^ 22 = (X + 2 ^ P * B) * 2 ^ 22 / 2 ^ P := by
  rw [add_mul, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos P)]
theorem top_lt (h : X < 2 ^ P) : X * 2 ^ 22 / 2 ^ P < 2 ^ 22 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right h (by decide))
theorem fresh_eq : p * 2 ^ 22 / 2 ^ P % 2 ^ (S + N + 22 - P) / 2 ^ (S - P + 22 - (P - S) % 23) = p / 2 ^ S % 2 ^ N / 2 ^ (23 * ((P - S) / 23)) :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow]
    rw [decide_eq_true (show 22 ≤ _ by omega), Bool.true_and]; congr 1
    exacts [decide_eq_decide.2 (by omega), by congr 1; omega]
theorem old_eq (h : X < 2 ^ P) : (X + 2 ^ P * B) / 2 ^ S % 2 ^ N % 2 ^ (P - S) = X / 2 ^ S % 2 ^ N := Nat.eq_of_testBit_eq fun i => by
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm X, Nat.testBit_two_pow_mul_add _ h]
  by_cases c : i < P - S
  · rw [decide_eq_true c, if_pos (by omega), Bool.true_and]
  · rw [decide_eq_false c, bit_high h (by omega), Bool.false_and, Bool.and_false]
theorem good_step (h : X < 2 ^ P) (hB : B < 2 ^ 1088) :
    let G := (X * 2 ^ 22 / 2 ^ P + B * 2 ^ 22) % 2 ^ (S + N + 22 - P) / 2 ^ (S - P + 22 - (P - S) % 23)
    Good ((X + 2 ^ P * B) / 2 ^ S % 2 ^ N) ↔ Good (X / 2 ^ S % 2 ^ N) ∧ under23 5 (G % 2 ^ 736) ∧ under23 4 (G / 2 ^ 736 % 2 ^ 368) := by
  intro G
  have l : G < 2 ^ 1110 := (Nat.div_le_self ..).trans_lt ((Nat.mod_le ..).trans_lt (by have := top_lt h; omega))
  rw [← good_short l, good_split (D := P - S), old_eq h, ← fresh_eq, ← top_add]
theorem top_next (h : X < 2 ^ P) : (X + 2 ^ P * B) * 2 ^ 22 / 2 ^ (P + 1088) = B / 2 ^ 1066 := Nat.eq_of_testBit_eq fun i => by
  simp only [Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow, add_comm X, Nat.testBit_two_pow_mul_add _ h]
  rw [decide_eq_true (by omega), if_neg (by omega), Bool.true_and]; congr 1; omega

theorem head_low {z m : ℕ} (h : k ≤ 1088 * (m + 1)) (h' : k ≤ 7616) : head z m % 2 ^ k = z % 2 ^ k := Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))
theorem spot_low (z : ℕ) : spot (z % 2 ^ 2048) = spot z := by
  have e (a) (h : 8 * (a + 8) ≤ 2048) := Strings.slice_low (p := z) (N := 2048) (a := a) (m := 8) h
  unfold spot
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
  exact if_congr .rfl (e 136 (by decide)) (e 146 (by decide))
theorem slice_head {z m c : ℕ} (h : X < 2 ^ (1088 * (m + 1))) (hc : 136 ≤ c) : slice X (spot (head z m) + c) w = slice X (spot z + c) w := by
  cases m with
  | zero => have e (a) : slice X (a + c) w = 0 := by rw [slice, Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right two_pos (by omega))), Nat.zero_mod]
            rw [e, e]
  | succ m => rw [← spot_low (head z _), head_low (by omega) (by omega), spot_low]
end Rime.Counted.Kept.Typed
