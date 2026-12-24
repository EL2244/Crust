import NistP.Inversion.CountThree

/-!
# Sizes of `f` and `g` under the rule of period three
-/
namespace NistP.Inversion

private theorem Three.sizes_f : ∀ k < 522,
    Three.cert.linear 65536 65536 71 188 (117 * k) 35 (1135 * 649612 ^ k) (1000 * 1000000 ^ k) (2 ^ k) 1
      = true := by decide +kernel

private theorem Three.sizes_g : ∀ k < 522,
    Three.cert.linear 65536 65536 71 188 (117 * k) 35 (1135 * 649612 ^ k) (1000 * 1000000 ^ k) 1 (2 ^ k)
      = true := by decide +kernel

/-- STATUS: rule of period three, inputs of `b` bits, `k ≤ 521`: after `n` steps with
`188 b + 35 ≤ 71 n + 117 k` we have `|g| < 2^k`, and `|f| < 2^k` unless `g = 0`. -/
theorem periodThree_size {b n k : Nat} (hk : k ≤ 521) (h : 188 * b + 35 ≤ 71 * n + 117 * k) {f g : Int}
    (hi : Input b f g) :
    (|(run periodThree (start f g) n).f| < 2 ^ k ∨ (run periodThree (start f g) n).g = 0) ∧
      |(run periodThree (start f g) n).g| < 2 ^ k := by
  constructor
  · exact_mod_cast or_zero (Cert.input_bound Three.valid Three.describes Three.start_ok
      (Three.sizes_f k (by omega)) h hi)
  · exact_mod_cast g_lt_of_lt_one hi.odd (Cert.input_bound Three.valid Three.describes Three.start_ok
      (Three.sizes_g k (by omega)) h hi)

example : 188 * 521 + 35 ≤ 71 * 1326 + 117 * 33 := by decide

end NistP.Inversion
