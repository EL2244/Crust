import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

namespace Refine.Aggregate.Rounds

theorem ofDigits_mod_sq (B : ℕ) (hB : 0 < B) (l : List ℕ) (h : ∀ x ∈ l, x < B) :
    Nat.ofDigits B l % B ^ 2 = l.getD 0 0 + B * l.getD 1 0 := by
  rw [Nat.ofDigits_mod_pow_eq_ofDigits_take 2 hB l h]
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [Nat.ofDigits]

theorem nonce_words (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ 64) (p w : ℕ) (hw : w ≤ 64) :
    Nat.ofDigits (2 ^ 64) l / 2 ^ p % 2 ^ w =
      (l.getD (p / 64) 0 + 2 ^ 64 * l.getD (p / 64 + 1) 0) / 2 ^ (p % 64) % 2 ^ w := by
  have e : 2 ^ p = (2 ^ 64) ^ (p / 64) * 2 ^ (p % 64) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h2 := ofDigits_mod_sq (2 ^ 64) (by positivity) (l.drop (p / 64)) fun x hx => h x (List.mem_of_mem_drop hx)
  have g (i : ℕ) : (l.drop (p / 64)).getD i 0 = l.getD (p / 64 + i) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [g, g, Nat.add_zero] at h2
  rw [e, ← Nat.div_div_eq_div_mul, Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by positivity) l h, ← h2,
    ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  rw [← pow_add, ← pow_mul]
  exact pow_dvd_pow 2 (by omega)

theorem mask_eq (w : ℕ) (hw : w ≤ 64) : (2 ^ 64 - 1) >>> (64 - w) = 2 ^ w - 1 := by
  interval_cases w <;> rfl

theorem nonce_bits (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ 64) (p w : ℕ) (hw : w ≤ 64) :
    ((l.getD (p / 64) 0 ||| l.getD (p / 64 + 1) 0 <<< 64) >>> (p % 64)) % 2 ^ 64 &&& (2 ^ 64 - 1) >>> (64 - w) =
      Nat.ofDigits (2 ^ 64) l / 2 ^ p % 2 ^ w := by
  have ha : l.getD (p / 64) 0 < 2 ^ 64 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : l[p / 64]? with
    | none => simp
    | some x => exact h x (List.mem_of_getElem? e)
  rw [nonce_words l h p w hw, mask_eq w hw, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hw),
    Nat.shiftRight_eq_div_pow, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq, Nat.add_comm,
    Nat.mul_comm]

theorem block_lt (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ 64) (bits : ℕ) (hl : l.length = (bits + 63) / 64) :
    Nat.ofDigits (2 ^ 64) l < 2 ^ bits ↔ bits % 64 = 0 ∨ ∃ x, l.getLast? = some x ∧ x >>> (bits % 64) = 0 := by
  have full := Nat.ofDigits_lt_base_pow_length (b := 2 ^ 64) (by norm_num) h
  by_cases c : bits % 64 = 0
  · rw [← pow_mul, show 64 * l.length = bits by omega] at full
    exact ⟨fun _ => .inl c, fun _ => full⟩
  · have e : 2 ^ bits = (2 ^ 64) ^ (bits / 64) * 2 ^ (bits % 64) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have hq : bits / 64 + 1 = l.length := by omega
    have hd : l.drop (bits / 64) = [l[bits / 64]'(by omega)] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le hq.ge]
    have hx : l.getLast? = some (l[bits / 64]'(by omega)) := by
      rw [List.getLast?_eq_getElem?, show l.length - 1 = bits / 64 by omega, List.getElem?_eq_getElem]
    rw [← Nat.div_eq_zero_iff_lt (by positivity), e, ← Nat.div_div_eq_div_mul,
      Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by positivity) l h, hd, Nat.ofDigits_singleton, hx]
    simp [c, Nat.shiftRight_eq_div_pow]

end Refine.Aggregate.Rounds
