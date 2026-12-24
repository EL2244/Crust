import NistP.Inversion.Count
import NistP.Inversion.HullBridge
import NistP.Inversion.CountDataMixed

/-!
# 52 half-delta steps, then the rule of period three

A first pass of 52 half-delta steps, then passes of the cheaper rule.  The proved bounds are five steps
lower than those for the rule of period three alone.
-/
namespace NistP.Inversion

/-- 52 half-delta steps, then the rule of period three from its beginning. -/
def halfThenThree : Rule := halfDelta.append 52 periodThree

theorem Mixed.valid : Mixed.cert.Valid := .of_check (by decide +kernel)

theorem Mixed.describes : Mixed.cert.Describes periodThree := fun k => by
  have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  show periodThree k = (Mixed.cert.phases.getD (k % 3) default).kind
  unfold periodThree
  rcases h with h | h | h <;> rw [h] <;> rfl

theorem Mixed.bridge_ok : Half.cert.bridge Mixed.cert 52 = true := by decide +kernel

private theorem Mixed.bound {b n q : Nat} (hx : Half.cert.finalAfter Mixed.cert 52 n (2 ^ b) q 1 = true)
    {f g : Int} (hi : Input b f g) :
    |(run halfThenThree (start f g) (52 + n)).f| < q ∨
      |(run halfThenThree (start f g) (52 + n)).g| < (1 : ℕ) :=
  Cert.bridge_sound Half.valid Mixed.valid Half.describes Mixed.describes Half.start_ok (by decide)
    Mixed.bridge_ok (by positivity) hx hi.odd hi.f_nonneg (by exact_mod_cast hi.f_le)
    (by have := hi.g_nonneg; omega) hi.g_le

/-- STATUS: 52 half-delta steps and then the rule of period three, 384-bit inputs: `g = 0` after 1011 or more
steps in all. -/
theorem halfThenThree_384_zero {f g : Int} (hi : Input 384 f g) {n : Nat} (hn : 1011 ≤ n) :
    (run halfThenThree (start f g) n).g = 0 :=
  (run_of_g_zero _ _ hn <| g_zero_of_lt_one hi.odd (Mixed.bound (n := 959) (by decide +kernel) hi)).1

/-- STATUS: the same rule, coprime 384-bit inputs: `f = ±1` after 1009 or more steps in all. -/
theorem halfThenThree_384_unit {f g : Int} (hi : Input 384 f g) (hc : Int.gcd f g = 1) {n : Nat}
    (hn : 1009 ≤ n) :
    (run halfThenThree (start f g) n).f = 1 ∨ (run halfThenThree (start f g) n).f = -1 := by
  refine unit_of_lt_three hi.odd hc ?_
  obtain rfl | rfl | h : n = 1009 ∨ n = 1010 ∨ 1011 ≤ n := by omega
  · exact or_zero (Mixed.bound (n := 957) (by decide +kernel) hi)
  · exact or_zero (Mixed.bound (n := 958) (by decide +kernel) hi)
  · exact .inr (halfThenThree_384_zero hi h)

/-- STATUS: the same rule, 521-bit inputs: `g = 0` after 1374 or more steps in all. -/
theorem halfThenThree_521_zero {f g : Int} (hi : Input 521 f g) {n : Nat} (hn : 1374 ≤ n) :
    (run halfThenThree (start f g) n).g = 0 :=
  (run_of_g_zero _ _ hn <| g_zero_of_lt_one hi.odd (Mixed.bound (n := 1322) (by decide +kernel) hi)).1

/-- STATUS: the same rule, coprime 521-bit inputs: `f = ±1` after 1372 or more steps in all. -/
theorem halfThenThree_521_unit {f g : Int} (hi : Input 521 f g) (hc : Int.gcd f g = 1) {n : Nat}
    (hn : 1372 ≤ n) :
    (run halfThenThree (start f g) n).f = 1 ∨ (run halfThenThree (start f g) n).f = -1 := by
  refine unit_of_lt_three hi.odd hc ?_
  obtain rfl | rfl | h : n = 1372 ∨ n = 1373 ∨ 1374 ≤ n := by omega
  · exact or_zero (Mixed.bound (n := 1320) (by decide +kernel) hi)
  · exact or_zero (Mixed.bound (n := 1321) (by decide +kernel) hi)
  · exact .inr (halfThenThree_521_zero hi h)

example : halfThenThree 51 = halfKind ∧ halfThenThree 52 = publicKind false false := by decide

end NistP.Inversion
