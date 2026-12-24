import Refine.MoulinMajorityFull.Proof.StreamKept
namespace Refine.MoulinMajorityFull
open Finset
variable {t : Xof} {m bits w : ℕ}

theorem join_words {A B r : ℕ} (hA : A < 2 ^ 64) (hr : r < 64) :
    A >>> r ||| (B <<< 1 % 2 ^ 64) <<< (63 - r) % 2 ^ 64 = (2 ^ 64 * B + A) / 2 ^ r % 2 ^ 64 := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_mul_add _ hA, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h : j < 64
  · by_cases c : j + r < 64
    · have : ¬ (63 - r ≤ j ∧ 1 ≤ j - (63 - r)) := by omega
      rw [if_pos c, Nat.add_comm r j]
      by_cases a : 63 - r ≤ j <;> by_cases b : 1 ≤ j - (63 - r) <;> simp_all
    · rw [if_neg c, Nat.testBit_lt_two_pow (hA.trans_le (Nat.pow_le_pow_right two_pos (by omega))),
        show j - (63 - r) - 1 = j + r - 64 by omega]
      simp [h, show 63 - r ≤ j by omega, show j - (63 - r) < 64 by omega, show 1 ≤ j - (63 - r) by omega]
  · rw [Nat.testBit_lt_two_pow (hA.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
    simp [h]
theorem lead_cut (t : Xof) {a n : ℕ} (h : a + w ≤ n) (hb : bits ≤ 8 * w) :
    lead t n / 2 ^ (8 * a) % 2 ^ bits = lead (t.past a) w % 2 ^ bits := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ n by omega)
  have d : 2 ^ bits ∣ 256 ^ w := by rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact pow_dvd_pow 2 hb
  rw [pow_mul, show 2 ^ 8 = 256 from rfl, lead_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (lead_lt ..),
    Nat.zero_add, ← lead_mod (t.past a) (show w ≤ b by omega), Nat.mod_mod_of_dvd _ d]

def Xof.vals (t : Xof) (m bits w n : ℕ) : List ℕ := (t.kept m bits w n).map (·.1)
theorem vals_succ (n : ℕ) : t.vals m bits w (n + 1) = t.vals m bits w n ++ if t.word bits w n < m then [t.word bits w n] else [] := by
  rw [Xof.vals, kept_succ, List.map_append]; split <;> rfl
theorem vals_add (a b : ℕ) : t.vals m bits w (a + b) = t.vals m bits w a ++ (t.past (w * a)).vals m bits w b := by
  induction b with
  | zero => simp [Xof.vals]
  | succ b ih => rw [← Nat.add_assoc, vals_succ, vals_succ, ih, word_past, List.append_assoc]
theorem vals_length_le (n : ℕ) : (t.vals m bits w n).length ≤ n := by rw [Xof.vals, List.length_map]; exact kept_length_le
theorem vals_prefix {n n' : ℕ} (h : n ≤ n') : t.vals m bits w n <+: t.vals m bits w n' := (kept_prefix h).map _

def addedAt {R : Type} [CommRing R] (n : ℕ) (c starts : ℕ → ℕ) (adds : ℕ → Bool) (d : ℕ → ℕ → R) (i : ℕ) : R :=
  ∑ l ∈ range n, if starts l ≤ i ∧ i < starts l + c l then (if adds l then 1 else -1) * d l (i - starts l) else 0
theorem addedAt_update {R : Type} [CommRing R] {n l : ℕ} (hl : l < n) (c starts : ℕ → ℕ) (adds : ℕ → Bool) (d : ℕ → ℕ → R) (k i : ℕ) :
    addedAt n (Function.update c l (c l + k)) starts adds d i = addedAt n c starts adds d i +
      if starts l + c l ≤ i ∧ i < starts l + c l + k then (if adds l then 1 else -1) * d l (i - starts l) else 0 := by
  unfold addedAt
  rw [← add_sum_erase _ _ (mem_range.2 hl), ← add_sum_erase _ _ (mem_range.2 hl), Function.update_self,
    sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)], add_right_comm]
  congr 1
  split_ifs <;> first | omega | simp
theorem sum_update {n l count k : ℕ} (hl : l < n) (c : ℕ → ℕ) (h : c l + k ≤ count) :
    ∑ x ∈ range n, (count - Function.update c l (c l + k) x) + k = ∑ x ∈ range n, (count - c x) := by
  rw [← add_sum_erase _ _ (mem_range.2 hl), ← add_sum_erase _ _ (mem_range.2 hl), Function.update_self,
    sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]]
  omega
end Refine.MoulinMajorityFull
