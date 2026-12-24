import NistP.Inversion.Count

/-!
# Sizes of `f` and `g` during half-delta divsteps

Late passes of an inversion can work on fewer words.
-/
namespace NistP.Inversion

private theorem Half.sizes : ∀ k < 522,
    (Half.cert.linear 65536 65536 56 129 (73 * k) 19 (1105 * 675537 ^ k) (1000 * 1000000 ^ k) (2 ^ k) 1 &&
     Half.cert.linear 65536 65536 56 129 (73 * k) 2 (1009 * 675537 ^ k) (1000 * 1000000 ^ k) 1 (2 ^ k))
      = true := by decide +kernel

/-- STATUS: half-delta rule, inputs of `b` bits, `k ≤ 521`: after `n` steps with
`129 b + 19 ≤ 56 n + 73 k` we have `|g| < 2^k`, and `|f| < 2^k` unless `g = 0`.
So this bound stays at `b` bits for about `b` steps and then falls by `56/73` of a bit a step (worst
case; typical inputs shrink from the start). -/
theorem halfDelta_size {b n k : Nat} (hk : k ≤ 521) (h : 129 * b + 19 ≤ 56 * n + 73 * k) {f g : Int}
    (hi : Input b f g) :
    (|(run halfDelta (start f g) n).f| < 2 ^ k ∨ (run halfDelta (start f g) n).g = 0) ∧
      |(run halfDelta (start f g) n).g| < 2 ^ k := by
  have := Half.sizes k (by omega)
  rw [Bool.and_eq_true] at this
  constructor
  · exact_mod_cast or_zero (Cert.input_bound Half.valid Half.describes Half.start_ok this.1 h hi)
  · exact_mod_cast g_lt_of_lt_one hi.odd
      (Cert.input_bound Half.valid Half.describes Half.start_ok this.2 (by omega) hi)

/-- STATUS: for coprime inputs both `|f|` and `|g|` are below `2^k` under the same condition (`1 ≤ k`). -/
theorem halfDelta_size_coprime {b n k : Nat} (hk0 : 1 ≤ k) (hk : k ≤ 521)
    (h : 129 * b + 19 ≤ 56 * n + 73 * k) {f g : Int} (hi : Input b f g) (hc : Int.gcd f g = 1) :
    |(run halfDelta (start f g) n).f| < 2 ^ k ∧ |(run halfDelta (start f g) n).g| < 2 ^ k := by
  obtain ⟨h1, h2⟩ := halfDelta_size hk h hi
  refine ⟨h1.elim id fun h0 => ?_, h2⟩
  have := natAbs_f_of_g_zero halfDelta (start f g) hi.odd n h0
  have h3 : (2 : Int) ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by decide) hk0
  have h4 : Int.gcd (start f g).f (start f g).g = 1 := hc
  rw [abs_lt]; omega

example : 129 * 521 + 19 ≤ 56 * 1000 + 73 * 154 := by decide

end NistP.Inversion
