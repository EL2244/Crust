import Mathlib

namespace Shared.Mldsa.ExpLink

def powModFast (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc % m
  | f + 1, acc, b, e =>
    if e = 0 then acc % m
    else powModFast m f (if e % 2 = 0 then acc else acc * b % m) (b * b % m) (e / 2)

theorem powModFast_eq (m : ℕ) : ∀ f acc b e, e < 2 ^ f → powModFast m f acc b e = acc * b ^ e % m
  | 0, acc, b, e, h => by
    have : e = 0 := by simpa using h
    simp [powModFast, this]
  | f + 1, acc, b, e, h => by
    unfold powModFast
    by_cases h0 : e = 0
    · simp [h0]
    · rw [if_neg h0, powModFast_eq m f _ _ (e / 2) (by rw [pow_succ] at h; omega)]
      have hb : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      by_cases h2 : e % 2 = 0
      · rw [if_pos h2]
        have he : b ^ e = (b * b) ^ (e / 2) := by
          rw [← pow_two, ← pow_mul]; congr 1; omega
        rw [he]
        exact hb.mul_left acc
      · rw [if_neg h2]
        have he : acc * b ^ e = acc * b * (b * b) ^ (e / 2) := by
          rw [← pow_two, ← pow_mul, mul_assoc, ← pow_succ']; congr 2; omega
        rw [he]
        exact (Nat.mod_modEq _ _).mul hb

def prattCheck (p a : ℕ) (fs : List ℕ) : Bool :=
  decide (1 < p) && decide (p < 2 ^ 128) && decide (fs.prod = p - 1) &&
    decide (powModFast p 128 1 a (p - 1) = 1) &&
    fs.all fun r => decide (powModFast p 128 1 a ((p - 1) / r) ≠ 1)

theorem pratt (p a : ℕ) (fs : List ℕ) (hfs : ∀ r ∈ fs, r.Prime)
    (h : prattCheck p a fs = true) : p.Prime := by
  simp only [prattCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have key : ∀ e, e ≤ p - 1 → ((a : ZMod p) ^ e = 1 ↔ powModFast p 128 1 a e = 1) := by
    intro e he
    rw [powModFast_eq p 128 1 a e (by omega), one_mul]
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt h1]
  refine lucas_primality p a ((key _ le_rfl).2 h4) fun r hr hd => ?_
  rw [← h3] at hd
  obtain ⟨s, hs, hrs⟩ := (Prime.dvd_prod_iff hr.prime).1 hd
  have : r = s := (Nat.prime_dvd_prime_iff_eq hr (hfs s hs)).1 hrs
  subst this
  exact fun hc => h5 r hs ((key _ (Nat.div_le_self _ _)).1 hc)

end Shared.Mldsa.ExpLink
