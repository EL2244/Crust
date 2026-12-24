import NistP.Protocol.HalfSize
import NistP.Protocol.Columns

/-!
# Other arrangements of public sums

Group identities behind further ways to arrange a verification: prepared keys, tables of signs that
several points share, chains cut into segments, and a table for the last product of signing.
Short multipliers, also with a precomputed multiple of the key (after Lim and Lee, CRYPTO 1994), are from Antipa, Brown, Gallant, Lambert, Struik and Vanstone
("Accelerated verification of ECDSA signatures", SAC 2005); writing scalars with digits
`±1` only, so that a table holds half of the sign patterns, follows Hamburg (ePrint 2012/309).
-/
namespace NistP.Vartime
open Finset

variable {n : ℕ} {A : Type*} [AddCommGroup A]

/-- STATUS: (Prepared keys) With the points `2^(l j) A`, `j < m`, of a key kept, the check
`s G - c A = R` is a sum with the `m` pieces of `u = v c` and with `v`. -/
theorem preparedKey_iff (h : PrimeExponent n A) {c s t v : ℤ} {l m : ℕ} (u : ℕ → ℤ)
    (hu : v * c ≡ ∑ j ∈ range m, u j * 2 ^ (l * j) [ZMOD n]) (ht : v * s ≡ t [ZMOD n])
    (hv : ¬ (n : ℤ) ∣ v) (G K R : A) :
    s • G - c • K = R ↔ t • G - ∑ j ∈ range m, u j • ((2 : ℤ) ^ (l * j) • K) - v • R = 0 := by
  rw [halfSize_iff h hu ht hv, sum_smul]
  simp only [mul_smul]

/-- STATUS: (Prepared keys) If `2^(l m) ≤ n < 2^(l (m + 1))`, every challenge `c` has a multiplier
`0 < v < 2^l` such that `v c` is congruent to a number below `2^(l m)` in size. -/
theorem exists_unbalanced_pair {l m : ℕ} (h₁ : 2 ^ (l * m) ≤ n) (h₂ : n < 2 ^ (l * (m + 1))) (c : ℤ) :
    ∃ u v : ℤ, v * c ≡ u [ZMOD n] ∧ |u| < 2 ^ (l * m) ∧ 0 < v ∧ v < 2 ^ l := by
  have p₁ : 0 < 2 ^ (l * m) := by positivity
  have p₂ : 0 < 2 ^ l := by positivity
  obtain ⟨u, v, h, hu, hv, hv'⟩ := exists_short_pair (n := n) (U := 2 ^ (l * m) - 1) (V := 2 ^ l - 1)
    (by omega) (by rwa [Nat.sub_add_cancel p₁, Nat.sub_add_cancel p₂, ← pow_add, ← Nat.mul_succ]) c
  rw [Nat.cast_sub p₁] at hu
  rw [Nat.cast_sub p₂] at hv'
  push_cast at hu hv'
  exact ⟨u, v, h, by omega, hv, by omega⟩

/-- STATUS: (Tables of signs) If the coefficient of `P₀` is `Σ e₀ⱼ 2^j` with signs `e₀ⱼ = ±1` and that of
`P_i` is `Σ e_ij 2^j`, the whole sum is `Σ_j 2^j e₀ⱼ (P₀ + Σ_i e₀ⱼ e_ij P_i)`. -/
theorem signTable_sum {ι : Type*} (s : Finset ι) (P₀ : A) (P : ι → A) (len : ℕ) {e₀ : ℕ → ℤ}
    (e : ι → ℕ → ℤ) (h₀ : ∀ j < len, e₀ j = 1 ∨ e₀ j = -1) :
    (∑ j ∈ range len, e₀ j * 2 ^ j) • P₀ + ∑ i ∈ s, (∑ j ∈ range len, e i j * 2 ^ j) • P i =
      ∑ j ∈ range len, (2 : ℤ) ^ j • e₀ j • (P₀ + ∑ i ∈ s, (e₀ j * e i j) • P i) := by
  simp only [sum_smul]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h1 : e₀ j * e₀ j = 1 := by rcases h₀ j (mem_range.1 hj) with h | h <;> simp [h]
  rw [smul_add, smul_add, smul_sum, smul_sum, smul_smul, mul_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  linear_combination -(2 ^ j * e i j) * h1

/-! If all `e_ij` are signs, the inner sums are among the `2^g` points `P₀ ± P₁ ± … ± P_g`, which make
one table for the group of points. -/

/-- An odd digit `2 z - 15` is `8 e₃ + 4 e₂ + 2 e₁ + e₀` for the signs `e_i = 2 z_i - 1` of the bits
of `z`. -/
example : ∀ z : ℕ, z < 16 →
    2 * (z : ℤ) - 15 = ∑ i ∈ range 4, (2 * ((z / 2 ^ i % 2 : ℕ) : ℤ) - 1) * 2 ^ i := by
  decide

/-- STATUS: (Segments) A sum over `l m` bit positions may be cut into `m` segments of `l` bit positions; the
sum is that of the segments' sums times `2^(l i)`. -/
theorem segmented_sum (C : ℕ → A) (l m : ℕ) :
    ∑ j ∈ range (l * m), (2 : ℤ) ^ j • C j =
      ∑ i ∈ range m, (2 : ℤ) ^ (l * i) • ∑ j ∈ range l, (2 : ℤ) ^ j • C (l * i + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, smul_sum]
    simp only [smul_smul, pow_add]

/-- STATUS: (A table for the secret key) With `T_i = a 2^(w i) mod n` kept, `r + Σ c_i T_i` over the
digits `c_i` of the unreduced challenge is `r + c a` modulo `n`. -/
theorem keyTable_modEq (a r w len : ℕ) (c : ℕ → ℕ) :
    r + ∑ i ∈ range len, c i * (a * 2 ^ (w * i) % n) ≡
      r + (∑ i ∈ range len, c i * 2 ^ (w * i)) * a [MOD n] := by
  refine Nat.ModEq.add_left _ ?_
  induction len with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, add_mul, mul_assoc, mul_comm (2 ^ _) a]
    exact ih.add ((Nat.mod_modEq _ _).mul_left _)

end NistP.Vartime
