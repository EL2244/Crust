import NistP.Inversion.InverseWord
import NistP.Inversion.Count
import NistP.Spec.P384
import NistP.Spec.P521

/-!
# Inversion modulo the primes and group orders of P-384 and P-521

The block algorithm and a word-level model whose long numbers follow one pass late (no code runs it), with the step counts of `Count.lean`.
Inputs are canonical (`0 ≤ x < M`), and `w` is `-1/M` modulo the power of two that a block divides by.
-/
namespace NistP.Inversion

/-- A canonical number whose product with `x` is 1 is the inverse in `ZMod p`. -/
theorem eq_inv_val {p : Nat} [Fact p.Prime] {x y : Int} (h0 : 0 ≤ y) (h1 : y < p)
    (h : (x = 0 ∧ y = 0) ∨ (p : Int) ∣ y * x - 1) : y = ((x : ZMod p)⁻¹).val := by
  have : (y : ZMod p) = (x : ZMod p)⁻¹ := by
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
      push_cast at this
      exact eq_inv_of_mul_eq_one_left (by linear_combination this)
  rw [← this, ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

theorem gcd_prime {p : Nat} (hp : p.Prime) {x : Int} (hx : ¬ (p : Int) ∣ x) : Int.gcd p x = 1 := by
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hx (Int.natCast_dvd.2 h)

theorem not_dvd_of_lt {p x : Int} (h0 : 0 ≤ x) (h1 : x < p) (h : x ≠ 0) : ¬ p ∣ x := fun hd =>
  h (Int.eq_zero_of_dvd_of_nonneg_of_lt h0 h1 hd)

/-- STATUS: For every rule, odd prime `p`, `0 ≤ x < p` and `w = -1/p` modulo `2^(N+j)`: if `N b` steps
reach `f = ±1` whenever `x` is prime to `p`, the block algorithm returns the canonical inverse of `x`,
and 0 for 0. -/
theorem inverse_prime (r : Rule) {p : Nat} [hp : Fact p.Prime] (ho : (p : Int) % 2 = 1)
    {N j b : Nat} {w x : Int} (hw : (2 : Int) ^ (N + j) ∣ w * p + 1) (h0 : 0 ≤ x) (hx : x < p)
    (hn : Int.gcd p x = 1 → (run r (start p x) (N * b)).f = 1 ∨ (run r (start p x) (N * b)).f = -1) :
    inverse r p w N j b x = ((x : ZMod p)⁻¹).val := by
  by_cases h : x = 0
  · subst h; rw [inverse_zero _ _ _ _ _ ho]; simp
  · obtain ⟨a, b, c⟩ := inverse_mul r N j b ho (by omega) hw
      (hn (gcd_prime hp.out (not_dvd_of_lt h0 hx h)))
    exact eq_inv_val a b (.inr c)

/-- STATUS: For an odd prime `p ≤ 2^bits` and `0 ≤ x < p`, `b` blocks of `N` half-delta steps with
`129 bits ≤ 56 N b + 110` (and `w = -1/p` modulo `2^(N+j)`) return the canonical inverse of `x` modulo
`p`, and 0 for 0. -/
theorem inverse_halfDelta {p bits : Nat} [hp : Fact p.Prime] (ho : (p : Int) % 2 = 1)
    (hb : (p : Int) ≤ 2 ^ bits) {N j b : Nat} (hn : 129 * bits ≤ 56 * (N * b) + 110) {w x : Int}
    (hw : (2 : Int) ^ (N + j) ∣ w * p + 1) (h0 : 0 ≤ x) (hx : x < p) :
    inverse halfDelta p w N j b x = ((x : ZMod p)⁻¹).val :=
  inverse_prime halfDelta ho hw h0 hx (halfDelta_unit hn (.of_le ho h0 hx.le hb))

/-- The model with a lagged update, for a prime `p = 2^n - δ`. -/
theorem portableInverse_prime {p n N passes : Nat} [hp : Fact p.Prime] {δ w x : Int}
    (e : 2 ^ n - δ = p) (h2 : 2 ≤ N) (h30 : N ≤ 30) (hq : passes ≤ 30) (hδ : 0 < δ)
    (hδ' : 65 * δ < 2 ^ n) (ho : (p : Int) % 2 = 1) (hw : (2 : Int) ^ (2 * N) ∣ w * p + 1)
    (hn : 129 * n ≤ 56 * (2 * N * passes) + 110) (h0 : 0 ≤ x) (hx : x < p) :
    portableInverse n δ w N passes x = ((x : ZMod p)⁻¹).val := by
  obtain ⟨a, b, c, d⟩ := portableInverse_spec (passes := passes) (w := w) (x := x) h2 h30 hq hδ hδ'
    (e ▸ ho) (e ▸ hw) h0 (by omega)
  rw [e] at b d
  refine eq_inv_val a b ?_
  by_cases h : x = 0
  · exact .inl ⟨h, c h⟩
  · exact .inr (d (halfDelta_unit hn (.of_le ho h0 hx.le (by omega))
      (gcd_prime hp.out (not_dvd_of_lt h0 hx h))))

/-- STATUS: Modulo the prime of P-521, any `b` blocks of `N` half-delta steps with `N b ≥ 1199`
return the canonical inverse of `0 ≤ x < p`, and 0 for 0 (`w = -1/p` modulo `2^(N+j)`). -/
theorem inverse_p521 {N j b : Nat} (hn : 1199 ≤ N * b) {w x : Int}
    (hw : (2 : Int) ^ (N + j) ∣ w * P521.p + 1) (h0 : 0 ≤ x) (hx : x < P521.p) :
    inverse halfDelta P521.p w N j b x = ((x : P521.F)⁻¹).val :=
  inverse_halfDelta (bits := 521) (by decide +kernel) (by decide +kernel) (by omega) hw h0 hx

/-- STATUS: The same modulo the group order of P-521. -/
theorem inverse_n521 {N j b : Nat} (hn : 1199 ≤ N * b) {w x : Int}
    (hw : (2 : Int) ^ (N + j) ∣ w * P521.n + 1) (h0 : 0 ≤ x) (hx : x < P521.n) :
    inverse halfDelta P521.n w N j b x = ((x : P521.S)⁻¹).val :=
  inverse_halfDelta (bits := 521) (by decide +kernel) (by decide +kernel) (by omega) hw h0 hx

/-- STATUS: Modulo the prime of P-384, any `b` blocks of `N` half-delta steps with `N b ≥ 883`
return the canonical inverse of `0 ≤ x < p`, and 0 for 0 (`w = -1/p` modulo `2^(N+j)`). -/
theorem inverse_p384 {N j b : Nat} (hn : 883 ≤ N * b) {w x : Int}
    (hw : (2 : Int) ^ (N + j) ∣ w * P384.p + 1) (h0 : 0 ≤ x) (hx : x < P384.p) :
    inverse halfDelta P384.p w N j b x = ((x : P384.F)⁻¹).val :=
  inverse_halfDelta (bits := 384) (by decide +kernel) (by decide +kernel) (by omega) hw h0 hx

/-- STATUS: The same modulo the group order of P-384. -/
theorem inverse_n384 {N j b : Nat} (hn : 883 ≤ N * b) {w x : Int}
    (hw : (2 : Int) ^ (N + j) ∣ w * P384.n + 1) (h0 : 0 ≤ x) (hx : x < P384.n) :
    inverse halfDelta P384.n w N j b x = ((x : P384.S)⁻¹).val :=
  inverse_halfDelta (bits := 384) (by decide +kernel) (by decide +kernel) (by omega) hw h0 hx

/-- STATUS: The model of an inversion with a lagged update, 20 passes of 30 + 30 steps, returns the canonical inverse of
`0 ≤ x < p` modulo the prime of P-521, and 0 for 0. -/
theorem portableInverse_p521 {x : Int} (h0 : 0 ≤ x) (hx : x < P521.p) :
    portableInverse 521 1 1 30 20 x = ((x : P521.F)⁻¹).val :=
  portableInverse_prime (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) h0 hx

/-- STATUS: The same modulo the group order of P-521. -/
theorem portableInverse_n521 {x : Int} (h0 : 0 ≤ x) (hx : x < P521.n) :
    portableInverse 521 (2 ^ 521 - P521.n) 0xd2f5ccd79a995c7 30 20 x = ((x : P521.S)⁻¹).val :=
  portableInverse_prime (sub_sub_cancel _ _) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) h0 hx

/-- STATUS: The same with 15 passes modulo the prime of P-384. -/
theorem portableInverse_p384 {x : Int} (h0 : 0 ≤ x) (hx : x < P384.p) :
    portableInverse 384 (2 ^ 384 - P384.p) 0x100000001 30 15 x = ((x : P384.F)⁻¹).val :=
  portableInverse_prime (sub_sub_cancel _ _) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) h0 hx

/-- STATUS: The same with 15 passes modulo the group order of P-384. -/
theorem portableInverse_n384 {x : Int} (h0 : 0 ≤ x) (hx : x < P384.n) :
    portableInverse 384 (2 ^ 384 - P384.n) 0xed46089e88fdc45 30 15 x = ((x : P384.S)⁻¹).val :=
  portableInverse_prime (sub_sub_cancel _ _) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) h0 hx

-- The definitions run: the inverse of 2 is `(p + 1)/2`.
example : portableInverse 521 1 1 30 20 2 = 2 ^ 520 := by decide +kernel
example : inverse halfDelta params384.p 0x100000001 59 5 15 2 = (params384.p + 1) / 2 := by
  decide +kernel

-- The input must be canonical: `x = p` is not sent to 0 (the first step exchanges `f` and `g`).
example : portableInverse 521 1 1 30 20 (2 ^ 521 - 1) ≠ 0 := by decide +kernel

end NistP.Inversion
