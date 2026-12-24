import NistP.Protocol.LatticeExec
import NistP.Protocol.HalfSize
import NistP.Spec.Params

/-!
# Finding and checking half-size scalars

Fast reductions take their quotients from the leading words of the numbers (Lehmer 1938; the same
device serves the binary GCD of Pornin, ePrint 2020/972), or shift and subtract at full length (Pornin,
ePrint 2020/454); see also ElSheikh, Keskinkurt Paksoy, Cenk and Hasan ("Accelerating EdDSA signature
verification with faster scalar size halving", TCHES 2025). No verdict rests on them: any integer matrix keeps the vectors in the lattice, so
that an inexact quotient costs length only, and the result is checked by one multiplication.
`reducedBasis` is a reference that shows what can be had, not a model of fast code.
-/
namespace NistP.Vartime

/-- STATUS: Integer combinations of vectors `(a, s)`, `(b, t)` with `a = s c`, `b = t c (mod n)`
are such vectors again, and the determinant is multiplied by that of the matrix. -/
theorem lattice_matrix {n : ℕ} {c a s b t : ℤ} (h₁ : s * c ≡ a [ZMOD n]) (h₂ : t * c ≡ b [ZMOD n])
    (p q p' q' : ℤ) :
    (p * s + q * t) * c ≡ p * a + q * b [ZMOD n] ∧
    (p' * s + q' * t) * c ≡ p' * a + q' * b [ZMOD n] ∧
    (p * a + q * b) * (p' * s + q' * t) - (p' * a + q' * b) * (p * s + q * t)
      = (p * q' - q * p') * (a * t - b * s) := by
  have key : ∀ p q : ℤ, (p * s + q * t) * c ≡ p * a + q * b [ZMOD n] := fun p q => by
    have := (h₁.mul_left p).add (h₂.mul_left q)
    rwa [show p * (s * c) + q * (t * c) = (p * s + q * t) * c by ring] at this
  exact ⟨key p q, key p' q', by ring⟩

theorem checkPair_iff {n l : ℕ} {c u v : ℤ} :
    checkPair n l c u v ↔ v * c ≡ u [ZMOD n] ∧ 0 < v ∧ v < 2 ^ l ∧ |u| < 2 ^ l := by
  have : u.natAbs < 2 ^ l ↔ |u| < 2 ^ l := by zify
  simp only [checkPair, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc, this,
    ← Int.dvd_iff_emod_eq_zero, Int.modEq_comm (a := v * c), Int.modEq_iff_dvd]

/-- STATUS: (Checked afterwards) For a pair `(u, v)` from whatever source with `v c = u (mod n)` and
`0 < v < n`, `s G - c K = R` holds exactly if `(v s mod n) G - u K - (v - 1) R = R`. No bound on `u` is
needed. -/
theorem halfSize_of_congr {A : Type*} [AddCommGroup A] {n : ℕ} (h : PrimeExponent n A) {c u v : ℤ}
    (hc : v * c ≡ u [ZMOD n]) (h0 : 0 < v) (hv : v < n) (s : ℤ) (G K R : A) :
    s • G - c • K = R ↔ (v * s % n) • G - u • K - (v - 1) • R = R :=
  halfSize_compare_iff h hc (Int.mod_modEq _ _).symm
    (not_dvd_of_abs_lt h0.ne' (by rwa [abs_of_pos h0])) G K R

/-- The same if the pair passes the check with
`2^l ≤ n`. -/
theorem halfSize_of_checkPair {A : Type*} [AddCommGroup A] {n l : ℕ} (h : PrimeExponent n A)
    (hl : 2 ^ l ≤ n) {c u v : ℤ} (hc : checkPair n l c u v) (s : ℤ) (G K R : A) :
    s • G - c • K = R ↔ (v * s % n) • G - u • K - (v - 1) • R = R := by
  obtain ⟨h1, h2, h3, -⟩ := checkPair_iff.1 hc
  have : (2 : ℤ) ^ l ≤ n := by exact_mod_cast hl
  exact halfSize_compare_iff h h1 (Int.mod_modEq _ _).symm
    (not_dvd_of_abs_lt h2.ne' (by rw [abs_of_pos h2]; omega)) G K R

/-- The invariant of the Euclidean algorithm. -/
structure Basis.Inv (n : ℕ) (c : ℤ) (B : ℕ) (r : Basis) : Prop where
  left : r.s * c ≡ r.a [ZMOD n]
  right : r.t * c ≡ r.b [ZMOD n]
  lt : r.b < r.a
  large : B < r.a
  signs : ∃ (σ : ℤ) (S T : ℕ), (σ = 1 ∨ σ = -1) ∧ r.s = -σ * S ∧ r.t = σ * T ∧ S ≤ T ∧ 0 < T ∧
    r.a * T + r.b * S = n

theorem Basis.Inv.step {n B : ℕ} {c : ℤ} {r : Basis} (h : r.Inv n c B) (hb : B < r.b) :
    r.step.Inv n c B ∧ 2 * (r.step.a * r.step.b) ≤ r.a * r.b := by
  obtain ⟨h1, h2, h3, -, σ, S, T, hσ, hs, ht, hST, hT, hn⟩ := h
  have hb0 : 0 < r.b := by omega
  have hq : 1 ≤ r.a / r.b := Nat.div_pos h3.le hb0
  have hd := Nat.div_add_mod r.a r.b
  have hm := Nat.mod_lt r.a hb0
  simp only [Basis.step]
  generalize r.a / r.b = q at *
  generalize r.a % r.b = m at *
  refine ⟨⟨h2, ?_, hm, hb, -σ, T, S + q * T, by omega, by rw [ht]; ring, ?_, by nlinarith,
    by nlinarith, ?_⟩, ?_⟩
  · have := h1.sub (h2.mul_left q)
    rw [← hd] at this
    convert this using 1 <;> push_cast <;> ring
  · rw [hs, ht]; push_cast; ring
  · rw [← hn, ← hd]; ring
  · have h4 : 2 * m ≤ r.a := by nlinarith
    calc 2 * (r.b * m) = 2 * m * r.b := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h4

theorem Basis.Inv.reduce {n B : ℕ} {c : ℤ} {r : Basis} (h : r.Inv n c B) : (r.reduce B).Inv n c B ∧ (r.reduce B).b ≤ B := by
  fun_induction Basis.reduce B r with
  | case1 r hb => exact ⟨h, hb⟩
  | case2 r hb ih => exact ih (h.step (by omega)).1

theorem Basis.Inv.steps {n B k : ℕ} {c : ℤ} {r : Basis} (h : r.Inv n c B) (hk : r.a * r.b < 2 ^ k) :
    ∃ j ≤ k, r.reduce B = Basis.step^[j] r := by
  induction k generalizing r with
  | zero =>
    have := h.lt
    refine ⟨0, le_rfl, ?_⟩
    rw [Basis.reduce, ite_eq_left]; · rfl
    rcases Nat.mul_eq_zero.1 (by omega : r.a * r.b = 0) with h | h <;> omega
  | succ k ih =>
    rw [Basis.reduce]
    split
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨h1, h2⟩ := h.step (by omega)
      obtain ⟨j, hj, e⟩ := ih h1 (by rw [pow_succ] at hk; omega)
      exact ⟨j + 1, by omega, e⟩

private theorem start_inv {n c B : ℕ} (hc : c < n) (hB : B < n) : Basis.Inv n c B ⟨n, 0, c, 1⟩ :=
  ⟨by simp [Int.modEq_iff_dvd], by simp, hc, hB, 1, 0, 1, .inl rfl, by simp, by simp, by simp, by simp, by simp⟩

theorem reducedBasis_inv {n c B : ℕ} (hc : c < n) (hB : B < n) : (reducedBasis n c B).Inv n c B ∧ (reducedBasis n c B).b ≤ B :=
  (start_inv hc hB).reduce

/-- STATUS: For `c, B < n ≤ 2^k`, Euclid's algorithm on `n` and `c` reaches a remainder of at most `B` within `2 k` steps. -/
theorem reducedBasis_steps {n c B k : ℕ} (hc : c < n) (hB : B < n) (hk : n ≤ 2 ^ k) :
    ∃ j ≤ 2 * k, reducedBasis n c B = Basis.step^[j] ⟨n, 0, c, 1⟩ := by
  refine (start_inv hc hB).steps ?_
  rw [two_mul, pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt hk (hc.trans_le hk) (by positivity)

/-- STATUS: For `c, B < n`, Euclid's algorithm on `n` and `c` ends at the first remainder of at most `B`; the two
vectors are then in the lattice and have determinant `±n`. -/
theorem reducedBasis_spec {n c B : ℕ} (hc : c < n) (hB : B < n) :
    let r := reducedBasis n c B
    r.s * c ≡ r.a [ZMOD n] ∧ r.t * c ≡ r.b [ZMOD n] ∧ r.b ≤ B ∧ B < r.a ∧
      |r.a * r.t - r.b * r.s| = n := by
  obtain ⟨⟨h1, h2, -, h4, σ, S, T, hσ, hs, ht, -, -, hn⟩, h⟩ := reducedBasis_inv hc hB
  refine ⟨h1, h2, h, h4, ?_⟩
  generalize reducedBasis n c B = r at *
  have : r.a * r.t - r.b * r.s = σ * n := by rw [hs, ht, ← hn]; push_cast; ring
  rw [this]
  rcases hσ with rfl | rfl <;> simp

/-- STATUS: The pair `(u, v)` that Euclid's algorithm gives for the bound `B` has `v c = u (mod n)`,
`|u| ≤ B`, `v > 0` and `v (B + 1) ≤ n`: any balance between the two lengths can be had. -/
theorem shortPair_spec {n c B : ℕ} (hc : c < n) (hB : B < n) :
    let p := shortPair n c B
    p.2 * c ≡ p.1 [ZMOD n] ∧ |p.1| ≤ B ∧ 0 < p.2 ∧ p.2 * (B + 1) ≤ n := by
  obtain ⟨⟨-, h2, -, h4, σ, S, T, hσ, -, ht, -, hT, hn⟩, h⟩ := reducedBasis_inv hc hB
  simp only [shortPair]
  generalize reducedBasis n c B = r at *
  have hle : (T : ℤ) * (B + 1) ≤ n := by
    have : T * (B + 1) ≤ n := by nlinarith
    exact_mod_cast this
  rcases hσ with rfl | rfl
  · rw [ite_eq_left (by omega)]
    exact ⟨h2, by simpa using h, by simp only; omega, by simpa [ht] using hle⟩
  · rw [ite_eq_right (by omega)]
    exact ⟨by simpa using h2.neg, by simpa using h, by simp only; omega, by simpa [ht] using hle⟩

/-- STATUS: With the bound `⌊√n⌋` both numbers are at most `√n` in size, so that the pair passes
the check for every `l` with `n < 2^(2 l)`. -/
theorem checkPair_shortPair {n c l : ℕ} (hc : c < n) (hn : 2 ≤ n)
    (hl : n < 2 ^ l * 2 ^ l) :
    checkPair n l c (shortPair n c n.sqrt).1 (shortPair n c n.sqrt).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := shortPair_spec hc (Nat.sqrt_lt_self (by omega : 1 < n))
  have h5 : (n.sqrt : ℤ) < 2 ^ l := by exact_mod_cast Nat.sqrt_lt.2 hl
  have h6 : (n : ℤ) < (n.sqrt + 1) * (n.sqrt + 1) := by exact_mod_cast Nat.lt_succ_sqrt n
  exact checkPair_iff.2 ⟨h1, h3, by nlinarith, by omega⟩

/-- STATUS: Run to the end, with the bound `1`, the same algorithm gives an inverse: for prime `n`
and `0 < c < n` the pair has `u v c = 1 (mod n)`. -/
theorem shortPair_inverse {n c : ℕ} (hn : n.Prime) (h0 : 0 < c) (hc : c < n) :
    (shortPair n c 1).1 * (shortPair n c 1).2 * c ≡ 1 [ZMOD n] := by
  obtain ⟨⟨-, h2, -, h4, σ, S, T, hσ, -, ht, -, hT, he⟩, h⟩ := reducedBasis_inv hc hn.one_lt
  simp only [shortPair]
  generalize reducedBasis n c 1 = r at *
  have hb : r.b = 1 := by
    by_contra hb
    have hb : r.b = 0 := by omega
    rw [hb, zero_mul, add_zero] at he
    have ha : r.a = n := ((Nat.dvd_prime hn).1 ⟨T, he.symm⟩).resolve_left (by omega)
    have hT1 : T = 1 := by rw [ha] at he; exact Nat.eq_of_mul_eq_mul_left hn.pos (by omega)
    rw [hb, ht, hT1] at h2
    have hd := Int.modEq_zero_iff_dvd.1 h2
    refine not_dvd_of_abs_lt (n := n) (v := c) (by omega) (by simpa using hc) ?_
    rcases hσ with rfl | rfl <;> simpa using hd
  rw [hb] at h2
  split <;> simpa [hb] using h2

/-- On P-384 both numbers have at most 192 bits, on P-521 at most 261. -/
example : params384.n < 2 ^ 192 * 2 ^ 192 ∧ params521.n < 2 ^ 261 * 2 ^ 261 := by decide +kernel

example : let c := params521.gx % params521.n
    let p := shortPair params521.n c (2 ^ 260)
    checkPair params521.n 261 c p.1 p.2 ∧ ¬ checkPair params521.n 250 c p.1 p.2 := by decide +kernel

end NistP.Vartime
