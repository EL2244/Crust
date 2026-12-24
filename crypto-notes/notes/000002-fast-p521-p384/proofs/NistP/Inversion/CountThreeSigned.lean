import NistP.Inversion.CountThree

/-!
# Signed inputs under the rule of period three

For `|g| ≤ f` the certificate of `CountThree.lean` gives two more steps than for `0 ≤ g ≤ f`.
-/
namespace NistP.Inversion

private theorem Three.start_signed : Three.cert.checkStart (-100) 100 100 157 = true := by decide +kernel

/-- The signed start lies in the first polygon after a division by `M ≥ 1.57 f`. -/
private theorem Three.signed {n M q q' : Nat} (hx : Three.cert.final n M q q' = true) {f g : Int}
    (hf : f % 2 = 1) (hg : |g| ≤ f) (hM : 157 * f ≤ 100 * M) :
    |(run periodThree (start f g) n).f| < q ∨ |(run periodThree (start f g) n).g| < q' := by
  rw [abs_le] at hg
  have hB : (0 : ℝ) < Three.cert.B := by exact_mod_cast (Cert.checkNumbers_sound Three.valid.numbers).B
  have hM' : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hf' : ((157 : Nat) : ℝ) * ((M : ℝ)⁻¹ * f) ≤ (100 : Nat) := by
    have : (157 : ℝ) * f ≤ 100 * M := by exact_mod_cast hM
    rw [mul_left_comm, inv_mul_le_iff₀ hM']; push_cast; linarith
  refine Cert.not_large Three.valid Three.describes _ hf (t := (M : ℝ)⁻¹) (by positivity)
    (Cert.start_mem Three.start_signed (by decide) (by positivity) (by omega) hf' (by push_cast; omega)
      (by push_cast; omega)) hx ?_ ?_ <;>
    (apply le_of_eq; push_cast; rw [div_pow]; field_simp)

private theorem Three.signed_bits {n b q : Nat} (hx : Three.cert.final n (157 * 2 ^ b / 100 + 1) q 1 = true)
    {f g : Int} (hf : f % 2 = 1) (hg : |g| ≤ f) (hM : f ≤ 2 ^ b) :
    |(run periodThree (start f g) n).f| < q ∨ |(run periodThree (start f g) n).g| < (1 : ℕ) :=
  Three.signed hx hf hg (by
    have : (f : Int) ≤ ((2 ^ b : Nat) : Int) := by exact_mod_cast hM
    generalize 2 ^ b = P at *
    omega)

/-- STATUS: rule of period three, odd `f ≤ 2^384` and `|g| ≤ f`: `g = 0` after 1018 or more steps. -/
theorem periodThree_384_signed_zero {f g : Int} (hf : f % 2 = 1) (hg : |g| ≤ f) (hM : f ≤ 2 ^ 384) {n : Nat}
    (hn : 1018 ≤ n) : (run periodThree (start f g) n).g = 0 :=
  (run_of_g_zero _ _ hn <| g_zero_of_lt_one hf <| Three.signed_bits (by decide +kernel) hf hg hM).1

/-- STATUS: rule of period three, odd `f ≤ 2^521` and `|g| ≤ f`: `g = 0` after 1381 or more steps. -/
theorem periodThree_521_signed_zero {f g : Int} (hf : f % 2 = 1) (hg : |g| ≤ f) (hM : f ≤ 2 ^ 521) {n : Nat}
    (hn : 1381 ≤ n) : (run periodThree (start f g) n).g = 0 :=
  (run_of_g_zero _ _ hn <| g_zero_of_lt_one hf <| Three.signed_bits (by decide +kernel) hf hg hM).1

/-- STATUS: rule of period three, coprime odd `f ≤ 2^384` and `|g| ≤ f`: `f = ±1` after 1016 or more steps. -/
theorem periodThree_384_signed_unit {f g : Int} (hf : f % 2 = 1) (hg : |g| ≤ f) (hM : f ≤ 2 ^ 384)
    (hc : Int.gcd f g = 1) {n : Nat} (hn : 1016 ≤ n) :
    (run periodThree (start f g) n).f = 1 ∨ (run periodThree (start f g) n).f = -1 := by
  refine unit_of_lt_three hf hc ?_
  obtain rfl | rfl | h : n = 1016 ∨ n = 1017 ∨ 1018 ≤ n := by omega
  · exact or_zero (Three.signed_bits (by decide +kernel) hf hg hM)
  · exact or_zero (Three.signed_bits (by decide +kernel) hf hg hM)
  · exact .inr (periodThree_384_signed_zero hf hg hM h)

/-- STATUS: rule of period three, coprime odd `f ≤ 2^521` and `|g| ≤ f`: `f = ±1` after 1379 or more steps. -/
theorem periodThree_521_signed_unit {f g : Int} (hf : f % 2 = 1) (hg : |g| ≤ f) (hM : f ≤ 2 ^ 521)
    (hc : Int.gcd f g = 1) {n : Nat} (hn : 1379 ≤ n) :
    (run periodThree (start f g) n).f = 1 ∨ (run periodThree (start f g) n).f = -1 := by
  refine unit_of_lt_three hf hc ?_
  obtain rfl | rfl | h : n = 1379 ∨ n = 1380 ∨ 1381 ≤ n := by omega
  · exact or_zero (Three.signed_bits (by decide +kernel) hf hg hM)
  · exact or_zero (Three.signed_bits (by decide +kernel) hf hg hM)
  · exact .inr (periodThree_521_signed_zero hf hg hM h)

end NistP.Inversion
