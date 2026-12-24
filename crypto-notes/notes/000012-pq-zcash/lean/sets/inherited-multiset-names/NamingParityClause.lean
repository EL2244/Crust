import Mathlib
/-! The naming test (Lemma 7(c)) and the bits of a digit (Lemma 7(a)). -/
open Finset
namespace InheritedNames.NameRangeEvidence

def q : ℤ := 4^18 - 347
def dv (B : ℤ) (k : ℕ) (d : ℕ → ℤ) : ℤ := ∑ t ∈ range k, B ^ t * d t

/-- generic naming test: s counts the top k digits below B-1; s = 0 fixes the top digits, s ≥ 1 lowers the value by at least B^j. -/
theorem naming_test_general (B : ℤ) (hB : 1 ≤ B) (j k : ℕ) (d : ℕ → ℤ) (hd : ∀ t, 0 ≤ d t ∧ d t < B) :
    let s := ∑ t ∈ range k, (B - 1 - d (j+t))
    0 ≤ s ∧ s ≤ k * (B-1) ∧ (s = 0 → dv B (j+k) d = B^(j+k) - B^j + dv B j d) ∧
      (1 ≤ s → dv B (j+k) d ≤ B^(j+k) - 2 * B^j + dv B j d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro s
    obtain ⟨a, b, c, e⟩ := ih
    have hs : s = ∑ t ∈ range k, (B - 1 - d (j+t)) + (B - 1 - d (j+k)) := sum_range_succ _ _
    have hv : dv B (j+(k+1)) d = dv B (j+k) d + B^(j+k) * d (j+k) := sum_range_succ _ _
    have h := hd (j+k)
    have hp : B^j ≤ B^(j+k) := pow_le_pow_right₀ hB (by omega)
    have hp0 : 0 < B^j := by positivity
    rw [hv, ← add_assoc j, pow_succ]
    generalize ∑ t ∈ range k, (B - 1 - d (j+t)) = s' at *
    refine ⟨by omega, by push_cast; nlinarith, fun h0 => ?_, fun h1 => ?_⟩
    · rw [c (by omega), show d (j+k) = B - 1 by omega]; ring
    · by_cases h0 : s' = 0
      · rw [c h0]; have : d (j+k) ≤ B - 2 := by omega
        nlinarith
      · have := e (by omega); have : d (j+k) ≤ B - 1 := by omega
        nlinarith

lemma dv_bd (B : ℤ) (hB : 1 ≤ B) (k : ℕ) (d : ℕ → ℤ) (hd : ∀ t, 0 ≤ d t ∧ d t < B) :
    0 ≤ dv B k d ∧ dv B k d < B ^ k := by
  induction k with
  | zero => simp [dv]
  | succ k ih =>
    have hv : dv B (k+1) d = dv B k d + B^k * d k := sum_range_succ _ _
    have h := hd k
    have hp0 : 0 < B^k := by positivity
    have : d k ≤ B - 1 := by omega
    rw [hv, pow_succ]; constructor <;> nlinarith

lemma qz {x : ℤ} (h : q ∣ x) (h1 : -1000000 < x) (h2 : x < 1000000) : x = 0 :=
  Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; norm_num [q]; omega)
lemma qv : q = 68719476389 := by norm_num [q]

/-- Naming test, base 4, the clause read mod q. -/
theorem naming_test_base4 (d : ℕ → ℤ) (hd : ∀ t, 0 ≤ d t ∧ d t < 4) :
    dv 4 18 d < q ↔ ∃ g, 0 ≤ g ∧ g < 4^8 ∧
      q ∣ 1024 * (∑ t ∈ range 13, (4 - 1 - d (5+t))) + 676 - dv 4 5 d - g := by
  obtain ⟨a, b, c, e⟩ := naming_test_general 4 (by norm_num) 5 13 d hd
  have l := dv_bd 4 (by norm_num) 5 d hd
  generalize ∑ t ∈ range 13, (4 - 1 - d (5+t)) = s at *
  have := qv
  norm_num at a b c e l ⊢
  exact ⟨fun h => ⟨1024 * s + 676 - dv 4 5 d, by omega, by omega, by simp⟩, fun ⟨g, h1, h2, h3⟩ => by
    have := qz h3 (by clear h3; omega) (by clear h3; omega); clear h3; omega⟩

/-- Naming test on bits: 7 base-4 cells. -/
theorem naming_test_bits (d : ℕ → ℤ) (hd : ∀ t, 0 ≤ d t ∧ d t < 2) :
    dv 2 36 d < q ↔ ∃ g, 0 ≤ g ∧ g < 4^7 ∧
      q ∣ 512 * (∑ t ∈ range 27, (2 - 1 - d (9+t))) + 164 - dv 2 9 d - g := by
  obtain ⟨a, b, c, e⟩ := naming_test_general 2 (by norm_num) 9 27 d hd
  have l := dv_bd 2 (by norm_num) 9 d hd
  generalize ∑ t ∈ range 27, (2 - 1 - d (9+t)) = s at *
  have := qv
  norm_num at a b c e l ⊢
  exact ⟨fun h => ⟨512 * s + 164 - dv 2 9 d, by omega, by omega, by simp⟩, fun ⟨g, h1, h2, h3⟩ => by
    have := qz h3 (by clear h3; omega) (by clear h3; omega); clear h3; omega⟩

/-- one digit string per residue. -/
theorem naming_digits_unique (B : ℤ) (hB : 1 ≤ B) (k : ℕ) (d d' : ℕ → ℤ) (hd : ∀ t, 0 ≤ d t ∧ d t < B)
    (hd' : ∀ t, 0 ≤ d' t ∧ d' t < B) (Q : ℤ) (h : dv B k d < Q) (h' : dv B k d' < Q)
    (hq : Q ∣ dv B k d - dv B k d') : ∀ t < k, d t = d' t := by
  have e : dv B k d = dv B k d' := by
    have := dv_bd B hB k d hd; have := dv_bd B hB k d' hd'
    have := Int.eq_zero_of_abs_lt_dvd hq (by rw [abs_lt]; omega)
    omega
  clear h h' hq
  induction k with
  | zero => simp
  | succ k ih =>
    have hv : ∀ d, dv B (k+1) d = dv B k d + B^k * d k := fun d => sum_range_succ _ _
    rw [hv, hv] at e
    have := dv_bd B hB k d hd; have := dv_bd B hB k d' hd'
    have hk : d k = d' k := by
      rcases lt_trichotomy (d k) (d' k) with p | p | p
      · have : d k + 1 ≤ d' k := p
        nlinarith
      · exact p
      · have : d' k + 1 ≤ d k := p
        nlinarith
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with p | rfl
    · exact ih (by rw [hk] at e; omega) t p
    · exact hk

/-- digit-bit forms (c, c' base-4 cells), over Z. -/
theorem digit_bits : ∀ d : Fin 16, ∀ σ : Fin 2,
    ((∃ c c' : Fin 4, d.val = σ + 2*c + 8*c') ↔ σ.val = d % 2) ∧
    ((∃ c c' : Fin 4, 2*d.val = c + 4*σ + 8*c') ↔ σ.val = d / 2 % 2) ∧
    ((∃ c c' : Fin 4, d.val = c + 4*σ + 8*c') ↔ σ.val = d / 4 % 2) ∧
    ((∃ c c' : Fin 4, 2*d.val = c + 4*c' + 16*σ) ↔ σ.val = d / 8 % 2) ∧
    (d.val < 8 → ((∃ c : Fin 4, d.val = σ + 2*c) ↔ σ.val = d % 2) ∧
      ((∃ c : Fin 4, d.val = 4*σ + c) ↔ σ.val = d / 4 % 2)) := by decide +kernel

#print axioms naming_test_base4
#print axioms naming_test_bits
#print axioms naming_digits_unique
#print axioms digit_bits
end InheritedNames.NameRangeEvidence
