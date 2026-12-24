import NistP.Inversion.Count
import NistP.Inversion.CountDataThree

/-!
# How many steps the rule of period three needs

Certificate: 667 slabs in three phases, rate `L = 1.299237`.
-/
namespace NistP.Inversion

theorem Three.valid : Three.cert.Valid := .of_check (by decide +kernel)

theorem Three.describes : Three.cert.Describes periodThree := fun k => by
  have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  show periodThree k = (Three.cert.phases.getD (k % 3) default).kind
  unfold periodThree
  rcases h with h | h | h <;> rw [h] <;> rfl

theorem Three.start_ok : Three.cert.checkStart 0 65537 65536 65536 = true := by decide +kernel

/-- STATUS: rule of period three, odd `f ≤ 2^b` and `0 ≤ g ≤ f (1 + 2^-16)`: `g = 0` after `n` steps whenever
`188 b + 1 ≤ 71 n`. -/
theorem periodThree_zero {b n : Nat} (h : 188 * b + 1 ≤ 71 * n) {f g : Int} (hi : Input b f g) :
    (run periodThree (start f g) n).g = 0 :=
  g_zero_of_lt_one hi.odd <|
    Cert.input_bound Three.valid Three.describes Three.start_ok (X := 71) (Y := 188) (Z := 0) (W := 1)
      (u := 1001) (d := 1000) (by decide +kernel) (by omega) hi

/-- STATUS: rule of period three, coprime inputs of `b` bits: `f = ±1` whenever `188 b ≤ 71 n + 196`. -/
theorem periodThree_unit {b n : Nat} (h : 188 * b ≤ 71 * n + 196) {f g : Int} (hi : Input b f g)
    (hc : Int.gcd f g = 1) :
    (run periodThree (start f g) n).f = 1 ∨ (run periodThree (start f g) n).f = -1 :=
  unit_of_lt_three hi.odd hc <| or_zero <|
    Cert.input_bound Three.valid Three.describes Three.start_ok (X := 71) (Y := 188) (Z := 196) (W := 0)
      (u := 4850) (d := 10000) (by decide +kernel) (by omega) hi

/-- STATUS: rule of period three, 521-bit inputs: `g = 0` after 1379 or more steps. -/
theorem periodThree_521_zero {f g : Int} (hi : Input 521 f g) {n : Nat} (hn : 1379 ≤ n) :
    (run periodThree (start f g) n).g = 0 :=
  (run_of_g_zero _ _ hn <| g_zero_of_lt_one hi.odd <|
    Cert.input_final Three.valid Three.describes Three.start_ok (by decide +kernel) hi).1

/-- STATUS: rule of period three, coprime 521-bit inputs: `f = ±1` after 1377 or more steps (27 passes
of 51). -/
theorem periodThree_521_unit {f g : Int} (hi : Input 521 f g) (hc : Int.gcd f g = 1) {n : Nat}
    (hn : 1377 ≤ n) : (run periodThree (start f g) n).f = 1 ∨ (run periodThree (start f g) n).f = -1 :=
  periodThree_unit (by omega) hi hc

/-- STATUS: rule of period three, 384-bit inputs: `g = 0` after 1016 or more steps. -/
theorem periodThree_384_zero {f g : Int} (hi : Input 384 f g) {n : Nat} (hn : 1016 ≤ n) :
    (run periodThree (start f g) n).g = 0 :=
  (run_of_g_zero _ _ hn <| g_zero_of_lt_one hi.odd <|
    Cert.input_final Three.valid Three.describes Three.start_ok (by decide +kernel) hi).1

/-- STATUS: rule of period three, coprime 384-bit inputs: `f = ±1` after 1014 or more steps. -/
theorem periodThree_384_unit {f g : Int} (hi : Input 384 f g) (hc : Int.gcd f g = 1) {n : Nat}
    (hn : 1014 ≤ n) : (run periodThree (start f g) n).f = 1 ∨ (run periodThree (start f g) n).f = -1 := by
  rcases hn.eq_or_lt with rfl | hn
  · exact unit_of_lt_three hi.odd hc <| or_zero <|
      Cert.input_final Three.valid Three.describes Three.start_ok (by decide +kernel) hi
  · exact periodThree_unit (by omega) hi hc

end NistP.Inversion
