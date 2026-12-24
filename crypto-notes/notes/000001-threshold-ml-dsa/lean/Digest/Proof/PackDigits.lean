import Digest.Proof.Round

/-!
# Digits of a response, a hint and a challenge

The digits lie in range, and the response, the hint and the challenge are read back from them.
-/

namespace Digest

open Finset Fips204

variable (z : Vector R 5) (h : Vector R2 6) (c : R)

/-- The code of one shifted coefficient of the response. -/
def shifted (m : Fin 5) (u : Fin 256) : ℕ := code (z[m][u] + 524091).toNat
/-- The six bits of the hint at one coefficient. -/
def hintBits (u : Fin 256) : ℕ := ∑ k ∈ range 6, (if hk : k < 6 then (h[k][u]).toNat else 0) * 2 ^ k

theorem digit_low (m : Fin 5) (u : Fin 256) :
    digit (digitsOf z h c) m u = (shifted z m u % 1024 + 631 * (shifted z m u / 2 ^ 19) : ℕ) := by
  fin_cases m <;> rfl

theorem digit_high (m : Fin 5) (u : Fin 256) :
    digit (digitsOf z h c) (5 + m) u = (shifted z m u / 1024 % 512 + 511 * (shifted z m u / 2 ^ 19) : ℕ) := by
  fin_cases m <;> rfl

theorem digit_last (u : Fin 256) : digit (digitsOf z h c) 10 u =
    (hintBits h u : ℕ) + (if c[u] = 1 then 64 else 0) + (if c[u] = -1 then 128 else 0) := by
  have : hintBits h u = ∑ k : Fin 6, (h[k][u]).toNat * 2 ^ k.val := by
    rw [hintBits, Finset.sum_range]; exact sum_congr rfl fun k _ => by rw [dif_pos k.isLt]; rfl
  rw [this]; rfl

private theorem bit_lt (u : Fin 256) (k : ℕ) : (if hk : k < 6 then (h[k][u]).toNat else 0) < 2 := by
  split_ifs
  · exact Bool.toNat_lt _
  · decide

theorem hintBits_lt (u : Fin 256) : hintBits h u < 64 := sum_digits_lt 2 6 _ (bit_lt h u)

theorem hintBits_bit (u : Fin 256) (k : Fin 6) : hintBits h u / 2 ^ k.val % 2 = (h[k][u]).toNat := by
  rw [hintBits, sum_digits_digit 2 6 _ (bit_lt h u) k k.isLt, dif_pos k.isLt]; rfl

variable {z c}

theorem shifted_spec (hz : ∀ (m : Fin 5) (u : Fin 256), z[m][u].natAbs < 524092) (m : Fin 5) (u : Fin 256) :
    shifted z m u < 2 ^ 20 ∧ (uncode (shifted z m u) : ℤ) = z[m][u] + 524091 := by
  have := hz m u
  have h1 : (z[m][u] + 524091).toNat ≤ 1048182 := by omega
  refine ⟨code_lt h1, ?_⟩
  rw [shifted, uncode_code h1]; omega

theorem inRange_digitsOf (hz : ∀ (m : Fin 5) (u : Fin 256), z[m][u].natAbs < 524092) :
    InRange (digitsOf z h c) := by
  have lo : ∀ m : Fin 5, Within 0 1654 (digit (digitsOf z h c) m) := fun m u => by
    have := (shifted_spec hz m u).1
    rw [digit_low]; omega
  have hi : ∀ m : Fin 5, Within 0 1022 (digit (digitsOf z h c) (5 + m)) := fun m u => by
    have := (shifted_spec hz m u).1
    rw [digit_high]; omega
  have last : Within 0 255 (digit (digitsOf z h c) 10) := fun u => by
    have := hintBits_lt h u
    rw [digit_last]; split_ifs <;> omega
  have none : Within 0 0 (digitsOf z h c 1 5) := fun u => ⟨le_rfl, le_rfl⟩
  intro r g
  fin_cases r <;> fin_cases g
  exacts [lo 0, lo 1, lo 2, lo 3, lo 4, hi 0, hi 1, hi 2, hi 3, hi 4, last, none]

theorem response_digitsOf (hz : ∀ (m : Fin 5) (u : Fin 256), z[m][u].natAbs < 524092) :
    (Vector.ofFn fun m : Fin 5 => Vector.ofFn fun u => digit (digitsOf z h c) m u +
      1024 * digit (digitsOf z h c) (5 + m) u - 524091) = z := by
  refine Vector.ext fun m hm => Vector.ext fun u hu => ?_
  obtain ⟨h1, h2⟩ := shifted_spec hz ⟨m, hm⟩ ⟨u, hu⟩
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn, digit_low, digit_high]
  unfold uncode at h2
  simp only [Fin.getElem_fin] at h2
  omega

theorem hint_digitsOf : (Vector.ofFn fun k : Fin 6 => Vector.ofFn fun u =>
    (digit (digitsOf z h c) 10 u).toNat.testBit k) = h := by
  refine Vector.ext fun k hk => Vector.ext fun u hu => ?_
  have h1 := hintBits_lt h ⟨u, hu⟩
  have h2 := hintBits_bit h ⟨u, hu⟩ ⟨k, hk⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (digit (digitsOf z h c) 10 ⟨u, hu⟩).toNat = hintBits h ⟨u, hu⟩ + 64 * a := by
    rw [digit_last]
    split_ifs
    exacts [⟨3, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩]
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn, ha, Nat.testBit_eq_decide_div_mod_eq]
  simp only [Fin.getElem_fin] at h2 ⊢
  have h3 : (hintBits h ⟨u, hu⟩ + 64 * a) / 2 ^ k % 2 = hintBits h ⟨u, hu⟩ / 2 ^ k % 2 := by
    interval_cases k <;> omega
  rw [h3, h2]
  cases h[k][u] <;> rfl

theorem challenge_digitsOf (hc : ∀ u : Fin 256, c[u].natAbs ≤ 1) : (Vector.ofFn fun u : Fin 256 =>
    digit (digitsOf z h c) 10 u / 64 % 2 - digit (digitsOf z h c) 10 u / 128 % 2) = c := by
  refine Vector.ext fun u hu => ?_
  have h1 := hintBits_lt h ⟨u, hu⟩
  have h2 := hc ⟨u, hu⟩
  rw [Vector.getElem_ofFn, digit_last]
  simp only [Fin.getElem_fin] at h2 ⊢
  split_ifs <;> omega

end Digest
