import NistP.Inversion.CountBack
import NistP.Inversion.CountBelow

/-!
# The exact number of half-delta steps for 521 bits

The convex-hull bound (1201 steps for `g = 0`, 1199 for `f = ±1`) is one more than the truth.
Other counts that meet a slow input of `CountLower.lean`: 590 for 256 bits, and 886 and 884 for signed inputs of
384 bits.  Unsigned inputs of 384 bits are in `CountExact384.lean`.
The search for `g = 0` visits about 2,300 states and the one for `f = ±1` about 12,000; the kernel checks
both searches in seconds.
-/
namespace NistP.Inversion

private theorem Half.back_zero : Half.cert.sweeps 521 1200 3 1 180 = true := by decide +kernel

private theorem Half.back_unit : Half.cert.sweeps 521 1198 5 3 250 = true := by decide +kernel

/-- STATUS: half-delta rule, 521-bit inputs: `g = 0` after 1200 or more steps; 1199 steps are not enough
(`halfDelta_slow_zero_521`). -/
theorem halfDelta_521_zero_exact {f g : Int} (hi : Input 521 f g) {n : Nat} (hn : 1200 ≤ n) :
    (run halfDelta (start f g) n).g = 0 :=
  (run_of_g_zero _ _ hn <| g_zero_of_or hi.odd <|
    Cert.input_sweeps Half.valid Half.describes Half.start_ok hi (by decide) Half.back_zero).1

/-- STATUS: half-delta rule, coprime 521-bit inputs: `f = ±1` after 1198 or more steps; 1197 steps are not
enough (`halfDelta_slow_unit_521`). -/
theorem halfDelta_521_unit_exact {f g : Int} (hi : Input 521 f g) (hc : Int.gcd f g = 1) {n : Nat}
    (hn : 1198 ≤ n) : (run halfDelta (start f g) n).f = 1 ∨ (run halfDelta (start f g) n).f = -1 := by
  rcases hn.eq_or_lt with rfl | hn
  · exact unit_of_lt_three hi.odd hc
      (Cert.input_sweeps Half.valid Half.describes Half.start_ok hi (by decide) Half.back_unit)
  · exact halfDelta_unit (by omega) hi hc

/-- STATUS: half-delta rule, odd `f ≤ 2^521` and `0 ≤ g ≤ f`: `n` steps give `g = 0` for all inputs exactly if `n ≥ 1200`,
and `f = ±1` for all coprime inputs exactly if `n ≥ 1198`. -/
theorem halfDelta_521_least (n : Nat) :
    (¬SlowZero halfDelta 521 n ↔ 1200 ≤ n) ∧ (¬SlowUnit halfDelta 521 n ↔ 1198 ≤ n) :=
  ⟨⟨fun h => Nat.le_of_not_lt fun c => h (halfDelta_slow_zero_521.below (by omega)),
    fun h ⟨_, _, a, b, c, d, e⟩ => e (halfDelta_521_zero_exact (.of_le a b c d) h)⟩,
   fun h => Nat.le_of_not_lt fun c => h (halfDelta_unit_521_below n c),
   fun h ⟨_, _, a, b, c, d, e, k⟩ => by have := halfDelta_521_unit_exact (.of_le a b c d) e h; omega⟩

end NistP.Inversion
