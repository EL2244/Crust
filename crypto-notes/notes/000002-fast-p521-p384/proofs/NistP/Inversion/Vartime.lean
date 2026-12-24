import Mathlib.Tactic
import NistP.Inversion.VartimeDefs

/-!
# Variable-time inversion of public numbers

Soundness of "propose and check"; the invariant of the binary GCD with unreduced cofactors under a
block with any admissible matrix; termination of the exact form.  Approximate comparisons (Pornin,
*Optimized binary GCD for modular inversion*, ePrint 2020/972) give admissible matrices, but may
make a number negative; that case is left here to the check and the fallback.
-/
namespace NistP.Inversion

/-- STATUS: Whatever the proposer returns, the checked result is the canonical inverse, provided
the fallback's is. -/
theorem checkedInverse_spec {M x : Int} (propose : Int → Option Int) {fallback : Int → Int}
    (h : 0 ≤ fallback x ∧ fallback x < M ∧ fallback x * x % M = 1) :
    0 ≤ checkedInverse M propose fallback x ∧ checkedInverse M propose fallback x < M ∧
    checkedInverse M propose fallback x * x % M = 1 := by
  unfold checkedInverse
  split
  · split_ifs with hc
    · exact hc
    · exact h
  · exact h

/-- For `x = 0` no proposal is accepted. -/
theorem checkedInverse_zero {M : Int} (propose : Int → Option Int) (fallback : Int → Int) :
    checkedInverse M propose fallback 0 = fallback 0 := by
  unfold checkedInverse
  split <;> simp

/-- After `K` halvings: `a 2^K = s U x` and `b 2^K = -s V x` modulo `M`, and `U b + V a = M`
exactly, with everything nonnegative. -/
structure Bin.Inv (M x : Int) (K : Nat) (t : Bin) : Prop where
  a : M ∣ t.a * 2 ^ K - t.s * t.U * x
  b : M ∣ t.b * 2 ^ K + t.s * t.V * x
  sum : t.U * t.b + t.V * t.a = M
  sign : t.s = 1 ∨ t.s = -1
  a0 : 0 ≤ t.a
  b0 : 0 ≤ t.b
  U0 : 0 ≤ t.U
  V0 : 0 ≤ t.V

theorem Bin.Inv.start {M x : Int} (hM : 0 ≤ M) (hx : 0 ≤ x) : (Bin.start M x).Inv M x 0 := by
  constructor <;> simp [Bin.start, hM, hx]

/-- STATUS: A block of `k` halvings with any nonnegative matrix of determinant `σ 2^k` keeps the
invariant of the binary GCD, provided the divisions are exact and the new numbers are not negative;
how the matrix was chosen does not matter. -/
theorem Bin.Inv.block {M x : Int} {K k : Nat} {t : Bin} (h : t.Inv M x K) {f0 g0 f1 g1 σ a b : Int}
    (hσ : σ = 1 ∨ σ = -1) (hdet : σ * (f0 * g1 - g0 * f1) = 2 ^ k)
    (h0 : 0 ≤ f0 ∧ 0 ≤ g0 ∧ 0 ≤ f1 ∧ 0 ≤ g1) (ha : 2 ^ k * a = σ * (f0 * t.a - g0 * t.b))
    (hb : 2 ^ k * b = σ * (g1 * t.b - f1 * t.a)) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    Bin.Inv M x (K + k) ⟨a, b, f0 * t.U + g0 * t.V, f1 * t.U + g1 * t.V, t.s * σ⟩ := by
  obtain ⟨p0, p1, p2, p3⟩ := h0
  have := h.U0; have := h.V0
  refine ⟨?_, ?_, ?_, ?_, a0, b0, by positivity, by positivity⟩
  · convert (h.a.mul_left (σ * f0)).sub (h.b.mul_left (σ * g0)) using 1
    linear_combination 2 ^ K * ha
  · convert (h.b.mul_left (σ * g1)).sub (h.a.mul_left (σ * f1)) using 1
    linear_combination 2 ^ K * hb
  · apply mul_left_cancel₀ (by positivity : (2 : Int) ^ k ≠ 0)
    linear_combination (f0 * t.U + g0 * t.V) * hb + (f1 * t.U + g1 * t.V) * ha
      + (t.U * t.b + t.V * t.a) * hdet + 2 ^ k * h.sum
  · rcases h.sign with e | e <;> rcases hσ with e' | e' <;> simp [e, e']

/-- STATUS: Whatever the comparisons return, `k` halvings from `(a, b)` with `b` odd give a
nonnegative matrix of determinant `σ 2^k` with row sums at most `2^k` and exact divisions.
So the only hypothesis of `Bin.Inv.block` that a wrong comparison can break is `a, b ≥ 0`. -/
theorem BinBlock.run_spec (c : Nat → Bool) {a b : Int} (hb : b % 2 = 1) (k : Nat) :
    let t := BinBlock.run c a b k
    t.b % 2 = 1 ∧ (t.σ = 1 ∨ t.σ = -1) ∧ t.σ * (t.f0 * t.g1 - t.g0 * t.f1) = 2 ^ k ∧
    (0 ≤ t.f0 ∧ 0 ≤ t.g0 ∧ 0 ≤ t.f1 ∧ 0 ≤ t.g1) ∧ t.f0 + t.g0 ≤ 2 ^ k ∧ t.f1 + t.g1 ≤ 2 ^ k ∧
    2 ^ k * t.a = t.σ * (t.f0 * a - t.g0 * b) ∧ 2 ^ k * t.b = t.σ * (t.g1 * b - t.f1 * a) := by
  induction k with
  | zero => simp [BinBlock.run, hb]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    simp only [BinBlock.run, pow_succ]
    generalize BinBlock.run c a b k = t at *
    unfold BinBlock.step
    split_ifs with e e'
    · have : 2 * (t.a / 2) = t.a := by omega
      exact ⟨h1, h2, by linear_combination 2 * h3, by simp only; omega, by simp only; omega,
        by simp only; omega, by linear_combination h7 + 2 ^ k * this, by linear_combination 2 * h8⟩
    · have : 2 * ((t.b - t.a) / 2) = t.b - t.a := by omega
      exact ⟨by simp only; omega, by simp only; omega, by linear_combination 2 * h3,
        by simp only; omega, by simp only; omega, by simp only; omega,
        by linear_combination h8 - h7 + 2 ^ k * this, by linear_combination 2 * h7⟩
    · have : 2 * ((t.a - t.b) / 2) = t.a - t.b := by omega
      exact ⟨h1, h2, by linear_combination 2 * h3, by simp only; omega, by simp only; omega,
        by simp only; omega, by linear_combination h7 - h8 + 2 ^ k * this,
        by linear_combination 2 * h8⟩

/-- While both numbers are positive the cofactors are at most `M`: they need no reduction. -/
theorem Bin.Inv.cofactors_le {M x : Int} {K : Nat} {t : Bin} (h : t.Inv M x K) (ha : 0 < t.a)
    (hb : 0 < t.b) : t.U ≤ M ∧ t.V ≤ M := by
  have := h.sum; have := h.U0; have := h.V0
  constructor <;> nlinarith

/-- At `b = 1` the inverse is `-s V / 2^K`; here `c` is any inverse of `2^K`. -/
theorem Bin.Inv.final {M x c : Int} {K : Nat} {t : Bin} (h : t.Inv M x K) (hb : t.b = 1)
    (hc : M ∣ 2 ^ K * c - 1) : M ∣ -t.s * t.V * c * x - 1 := by
  convert hc.sub (h.b.mul_left c) using 1; rw [hb]; ring

/-- Modulo `2^n - 1` the division by `2^K` is a multiplication by a power of two: a rotation. -/
theorem mersenne_inv_pow (n m K : Nat) (h : K ≤ n * m) :
    (2 ^ n - 1 : Int) ∣ 2 ^ K * 2 ^ (n * m - K) - 1 := by
  rw [← pow_add, Nat.add_sub_cancel' h, pow_mul]
  simpa using sub_dvd_pow_sub_pow ((2 : Int) ^ n) 1 m

theorem Bin.Inv.step {M x : Int} {K : Nat} {t : Bin} (h : t.Inv M x K) (hb : t.b % 2 = 1) :
    t.step.Inv M x (K + 1) ∧ t.step.b % 2 = 1 ∧ 2 * (t.step.a * t.step.b) ≤ t.a * t.b ∧
    Int.gcd t.step.a t.step.b = Int.gcd t.a t.b := by
  have a0 := h.a0; have b0 := h.b0
  have half : ∀ a b : Int, b % 2 = 1 → Int.gcd (2 * a) b = Int.gcd a b := fun a b hb => by
    have : IsCoprime 2 b := ⟨-(b / 2), 1, by omega⟩
    rw [Int.gcd_eq_natAbs, Int.natAbs_mul]
    exact Nat.Coprime.gcd_mul_left_cancel _ (Int.isCoprime_iff_gcd_eq_one.1 this)
  unfold Bin.step
  split_ifs with h1 h2
  · obtain ⟨c, hc⟩ : ∃ c, t.a = 2 * c := ⟨t.a / 2, by omega⟩
    have e : t.a / 2 = c := by omega
    refine ⟨?_, hb, by rw [e, hc]; linarith, by rw [e, hc, half _ _ hb]⟩
    simpa using h.block (k := 1) (f0 := 1) (g0 := 0) (f1 := 0) (g1 := 2) (σ := 1) (a := t.a / 2)
      (b := t.b) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) b0
  · obtain ⟨c, hc⟩ : ∃ c, t.b - t.a = 2 * c := ⟨(t.b - t.a) / 2, by omega⟩
    have e : (t.b - t.a) / 2 = c := by omega
    refine ⟨?_, by simp only; omega, by rw [e]; nlinarith, ?_⟩
    · simpa using h.block (k := 1) (f0 := 1) (g0 := 1) (f1 := 2) (g1 := 0) (σ := -1)
        (a := (t.b - t.a) / 2) (b := t.a) (by simp) (by simp) (by simp) (by omega) (by omega)
        (by omega) a0
    · rw [e, ← half c t.a (by omega), ← hc, Int.gcd_comm t.a]; simp
  · obtain ⟨c, hc⟩ : ∃ c, t.a - t.b = 2 * c := ⟨(t.a - t.b) / 2, by omega⟩
    have e : (t.a - t.b) / 2 = c := by omega
    refine ⟨?_, hb, by rw [e]; nlinarith, ?_⟩
    · simpa using h.block (k := 1) (f0 := 1) (g0 := 1) (f1 := 0) (g1 := 2) (σ := 1)
        (a := (t.a - t.b) / 2) (b := t.b) (by simp) (by simp) (by simp) (by omega) (by omega)
        (by omega) b0
    · rw [e, ← half c t.b hb, ← hc]; simp

/-- STATUS: The exact binary GCD from `(x, M)`, `x ≥ 0`, `M` odd and positive, keeps the invariant and has
`a = 0` and `b = gcd(x, M)` after `n` halvings as soon as `x M < 2^n`. -/
theorem Bin.run_spec {M x : Int} (hM : M % 2 = 1) (h0 : 0 ≤ M) (hx : 0 ≤ x) (n : Nat) :
    (Nat.repeat Bin.step n (Bin.start M x)).Inv M x n ∧
    (x * M < 2 ^ n → (Nat.repeat Bin.step n (Bin.start M x)).a = 0 ∧
      (Nat.repeat Bin.step n (Bin.start M x)).b = Int.gcd x M) := by
  have key : let t := Nat.repeat Bin.step n (Bin.start M x)
      t.Inv M x n ∧ t.b % 2 = 1 ∧ 2 ^ n * (t.a * t.b) ≤ x * M ∧ Int.gcd t.a t.b = Int.gcd x M := by
    induction n with
    | zero => exact ⟨Bin.Inv.start h0 hx, hM, by simp [Nat.repeat, Bin.start], rfl⟩
    | succ n ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
      obtain ⟨j1, j2, j3, j4⟩ := i1.step i2
      refine ⟨j1, j2, le_trans ?_ i3, j4.trans i4⟩
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left j3 (by positivity)
  obtain ⟨i1, i2, i3, i4⟩ := key
  refine ⟨i1, fun h => ?_⟩
  generalize Nat.repeat Bin.step n (Bin.start M x) = t at *
  have := i1.a0; have := i1.b0
  have hp : (0 : Int) < 2 ^ n := by positivity
  have h1 : t.a * t.b < 1 := lt_of_mul_lt_mul_left (by linarith) hp.le
  have ha : t.a = 0 := by
    by_contra hc
    have : 0 < t.a * t.b := mul_pos (by omega) (by omega)
    omega
  refine ⟨ha, ?_⟩
  rw [← i4, ha, Int.gcd_zero_left]; omega

-- The inverse of 7 modulo 31: after ten halvings `b = 1`, and `2^10 = 1` modulo 31.
example : (Nat.repeat Bin.step 10 (Bin.start 31 7)).b = 1 ∧
    (fun t : Bin => -t.s * t.V % 31) (Nat.repeat Bin.step 10 (Bin.start 31 7)) = 9 := by decide

end NistP.Inversion
