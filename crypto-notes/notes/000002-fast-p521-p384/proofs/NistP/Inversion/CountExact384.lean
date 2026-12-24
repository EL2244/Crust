import NistP.Inversion.CountTree
import NistP.Inversion.CountBelow
import NistP.Inversion.Exact384.Zero0
import NistP.Inversion.Exact384.Zero1
import NistP.Inversion.Exact384.Zero2
import NistP.Inversion.Exact384.Unit0
import NistP.Inversion.Exact384.Unit1
import NistP.Inversion.Exact384.Unit2
import NistP.Inversion.Exact384.Unit3
import NistP.Inversion.Exact384.Unit4
import NistP.Inversion.Exact384.Unit5
import NistP.Inversion.Exact384.Unit6

/-!
# The exact number of half-delta steps for 384 bits

As for 521 bits, the convex-hull bound (885 steps for `g = 0`, 883 for `f = ±1`) is one more than the truth.  The trees
have billions of states, so the searches run as compiled code (`native_decide`), in ten parts; the replay in the
kernel does not repeat them.
-/
namespace NistP.Inversion
open Exact384

/-- STATUS: half-delta rule, odd `f ≤ 2^384` and `0 ≤ g ≤ f (1 + 2^-16)`: `g = 0` after 884 or more steps.  Rests on
`native_decide`. -/
theorem halfDelta_384_zero_exact {f g : Int} (hi : Input 384 f g) {n : Nat} (hn : 884 ≤ n) :
    (run halfDelta (start f g) n).g = 0 :=
  (run_of_g_zero _ _ hn <| g_zero_of_or hi.odd <| Tree.input_sound (N := 3) (by decide)
    (fun | 0, _ => zero0 | 1, _ => zero1 | 2, _ => zero2) hi).1

/-- STATUS: half-delta rule, the same inputs, coprime: `f = ±1` after 882 or more steps.  Rests on `native_decide`. -/
theorem halfDelta_384_unit_exact {f g : Int} (hi : Input 384 f g) (hc : Int.gcd f g = 1) {n : Nat}
    (hn : 882 ≤ n) : (run halfDelta (start f g) n).f = 1 ∨ (run halfDelta (start f g) n).f = -1 := by
  rcases hn.eq_or_lt with rfl | hn
  · exact unit_of_lt_three hi.odd hc <| Tree.input_sound (N := 7) (by decide)
      (fun | 0, _ => unit0 | 1, _ => unit1 | 2, _ => unit2 | 3, _ => unit3 | 4, _ => unit4 | 5, _ => unit5
           | 6, _ => unit6) hi
  · exact halfDelta_unit (by omega) hi hc

/-- STATUS: half-delta rule, odd `f ≤ 2^384` and `0 ≤ g ≤ f`: `n` steps give `g = 0` for all inputs exactly if `n ≥ 884`,
and `f = ±1` for all coprime inputs exactly if `n ≥ 882`.  Rests on `native_decide`. -/
theorem halfDelta_384_least (n : Nat) :
    (¬SlowZero halfDelta 384 n ↔ 884 ≤ n) ∧ (¬SlowUnit halfDelta 384 n ↔ 882 ≤ n) :=
  ⟨⟨fun h => Nat.le_of_not_lt fun c => h (halfDelta_slow_zero_384.below (by omega)),
    fun h ⟨_, _, a, b, c, d, e⟩ => e (halfDelta_384_zero_exact (.of_le a b c d) h)⟩,
   fun h => Nat.le_of_not_lt fun c => h (halfDelta_unit_384_below n c),
   fun h ⟨_, _, a, b, c, d, e, k⟩ => by have := halfDelta_384_unit_exact (.of_le a b c d) e h; omega⟩

end NistP.Inversion
