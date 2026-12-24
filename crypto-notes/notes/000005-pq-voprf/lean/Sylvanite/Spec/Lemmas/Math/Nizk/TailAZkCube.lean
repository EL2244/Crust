import Sylvanite.Spec.Lemmas.Math.Nizk.CubeMore
/-!
`foldAll` with one more challenge and on tables that vanish except at the lowest or the highest point; indices that
are not `reserved`.
-/
open Polynomial ENNReal
namespace Sylvanite.Nizk.ZkA

section Fold
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem foldAll_take_succ (μ : ℕ) (rs : List K) (T : ℕ → V) {j : ℕ} (h : j < μ)
    (hl : j < rs.length) :
    foldAll μ (rs.take (j + 1)) T = fold (2 ^ (μ - j - 1)) rs[j] (foldAll μ (rs.take j) T) := by
  rw [List.take_succ_eq_append_getElem hl, foldAll_snoc (by simp; omega)]
  simp [min_eq_left hl.le]

/-- Only the lowest point above `i` carries a value. -/
theorem foldAll_low (ν : ℕ) (rs : List K) (T : ℕ → V) (i : ℕ)
    (h : ∀ b, 0 < b → b < 2 ^ rs.length → T (b * 2 ^ ν + i) = 0) :
    foldAll (rs.length + ν) rs T i = (rs.map (1 - ·)).prod • T i := by
  induction rs generalizing T with
  | nil => cases ν <;> simp [foldAll]
  | cons r rs ih =>
    have e : (r :: rs).length + ν = (rs.length + ν) + 1 := by simp; omega
    have hp : 0 < 2 ^ rs.length := by positivity
    have e2 : ∀ b, b * 2 ^ ν + i + 2 ^ (rs.length + ν) = (b + 2 ^ rs.length) * 2 ^ ν + i := by
      intro b; rw [pow_add]; ring
    simp only [List.length_cons, pow_succ] at h
    rw [e, foldAll, ih]
    · have := e2 0
      simp only [zero_mul, zero_add] at this
      simp only [fold, this, h _ hp (by omega), List.map_cons, List.prod_cons]; module
    · intro b h1 h2
      simp only [fold, e2, h b h1 (by omega), h (b + 2 ^ rs.length) (by omega) (by omega)]; simp

/-- Only the highest point above `i` carries a value. -/
theorem foldAll_high (ν : ℕ) (rs : List K) (T : ℕ → V) (i : ℕ)
    (h : ∀ b, b + 1 < 2 ^ rs.length → T (b * 2 ^ ν + i) = 0) :
    foldAll (rs.length + ν) rs T i = rs.prod • T ((2 ^ rs.length - 1) * 2 ^ ν + i) := by
  induction rs generalizing T with
  | nil => cases ν <;> simp [foldAll]
  | cons r rs ih =>
    have e : (r :: rs).length + ν = (rs.length + ν) + 1 := by simp; omega
    have hp : 0 < 2 ^ rs.length := by positivity
    have e2 : ∀ b, b * 2 ^ ν + i + 2 ^ (rs.length + ν) = (b + 2 ^ rs.length) * 2 ^ ν + i := by
      intro b; rw [pow_add]; ring
    simp only [List.length_cons, pow_succ] at h ⊢
    rw [show rs.length + 1 + ν = rs.length + ν + 1 by omega, foldAll, ih]
    · simp only [fold, e2, h (2 ^ rs.length - 1) (by omega), List.prod_cons]
      rw [show 2 ^ rs.length - 1 + 2 ^ rs.length = 2 ^ rs.length * 2 - 1 by omega]; module
    · intro b h1
      simp only [fold, e2, h b (by omega), h (b + 2 ^ rs.length) (by omega)]; simp

end Fold

theorem reserved_none {μ n : ℕ} (h0 : n ≠ 0) (h1 : n ≠ 2 ^ μ - 1)
    (h : ∀ j, 1 ≤ j → j < μ → n ≠ 2 ^ (μ - j) ∧ n ≠ 2 ^ μ - 1 - 2 ^ (μ - j)) :
    reserved μ n = none := by
  simp only [reserved, h0, h1, if_false, List.findSome?_eq_none_iff, List.mem_range'_1]
  intro j hj
  have := h j hj.1 (by omega)
  simp [this.1, this.2]

theorem two_dvd_pow {a : ℕ} (h : 1 ≤ a) : ∃ c, 0 < c ∧ 2 ^ a = 2 * c :=
  ⟨2 ^ (a - 1), by positivity, by rw [← pow_succ']; congr 1; omega⟩

theorem pow_cases (a ν : ℕ) : (a < ν ∧ 2 ^ a < 2 ^ ν) ∨ 2 ^ a = 2 ^ ν ∨
    ∃ c, 2 ^ a = c * 2 ^ (ν + 1) := by
  rcases lt_trichotomy a ν with h | rfl | h
  · exact .inl ⟨h, Nat.pow_lt_pow_right (by omega) h⟩
  · simp
  · exact .inr (.inr ⟨2 ^ (a - (ν + 1)), by rw [← pow_add]; congr 1; omega⟩)

theorem odd_mul_ne {b c h : ℕ} (hp : 0 < h) : b * (h * 2) + h ≠ c * (h * 2) := by
  intro e
  have : (2 * b + 1) * h = (2 * c) * h := by linarith
  have := Nat.eq_of_mul_eq_mul_right hp this
  omega

theorem reserved_above_unit {j ν b : ℕ} (hν : 1 ≤ ν) (hb : 0 < b) :
    reserved (j + (ν + 1)) (b * 2 ^ (ν + 1) + 2 ^ ν) = none := by
  obtain ⟨c, hc, e⟩ := two_dvd_pow hν
  obtain ⟨c', hc', e'⟩ := two_dvd_pow (a := j + (ν + 1)) (by omega)
  have e3 : b * 2 ^ (ν + 1) = 2 * (b * 2 ^ ν) := by ring
  have e4 : 2 ^ ν ≤ b * 2 ^ ν := Nat.le_mul_of_pos_left _ hb
  refine reserved_none (by omega) (by omega) fun i h1 h2 => ?_
  obtain ⟨c2, hc2, e2⟩ := two_dvd_pow (a := j + (ν + 1) - i) (by omega)
  have : 2 ^ (j + (ν + 1) - i) < 2 ^ (j + (ν + 1)) := Nat.pow_lt_pow_right (by omega) (by omega)
  refine ⟨?_, by omega⟩
  rcases pow_cases (j + (ν + 1) - i) ν with h | h | ⟨d, h⟩
  · omega
  · omega
  · rw [h, pow_succ]; exact odd_mul_ne (by positivity)

theorem reserved_below_comp {j ν b : ℕ} (hν : 1 ≤ ν) (hb : b + 1 < 2 ^ j) :
    reserved (j + (ν + 1)) (b * 2 ^ (ν + 1) + (2 ^ ν - 1)) = none := by
  obtain ⟨c, hc, e⟩ := two_dvd_pow hν
  have e3 : b * 2 ^ (ν + 1) = 2 * (b * 2 ^ ν) := by ring
  have e5 : 2 ^ (j + (ν + 1)) = 2 ^ j * 2 ^ (ν + 1) := pow_add ..
  have e6 : (b + 2) * 2 ^ (ν + 1) ≤ 2 ^ j * 2 ^ (ν + 1) := Nat.mul_le_mul_right _ (by omega)
  have e7 : (b + 2) * 2 ^ (ν + 1) = 2 * (b * 2 ^ ν) + 4 * 2 ^ ν := by ring
  refine reserved_none (by omega) (by omega) fun i h1 h2 => ?_
  obtain ⟨c2, hc2, e2⟩ := two_dvd_pow (a := j + (ν + 1) - i) (by omega)
  have : 2 ^ (j + (ν + 1) - i) < 2 ^ (j + (ν + 1)) := Nat.pow_lt_pow_right (by omega) (by omega)
  refine ⟨by omega, ?_⟩
  rcases pow_cases (j + (ν + 1) - i) ν with h | h | ⟨d, h⟩
  · omega
  · omega
  · intro h'
    refine odd_mul_ne (b := b + d) (c := 2 ^ j) (h := 2 ^ ν) (by positivity) ?_
    rw [← pow_succ, add_mul, ← h, ← e5]; omega

end Sylvanite.Nizk.ZkA
