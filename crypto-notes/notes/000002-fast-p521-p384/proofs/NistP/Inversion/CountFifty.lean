import NistP.Inversion.Count
import NistP.Inversion.CountDataFifty

/-!
# How many steps the rule of period 50 needs

Identical passes of 50 steps cannot keep the period of three; each pass ends with two steps `(-, 0)`, `(+, 1)`.
28 passes (1400 steps) suffice for 521 bits and 21 passes (1050 steps) for 384 bits.
-/
namespace NistP.Inversion

private theorem Fifty.part (a : Nat)
    (h : (List.range 10).all (fun i => Fifty.cert.checkPhase (a + i)) = true) {k : Nat} (h1 : a ≤ k)
    (h2 : k < a + 10) : Fifty.cert.checkPhase k = true := by
  have := List.all_eq_true.1 h (k - a) (List.mem_range.2 (by omega))
  rwa [show a + (k - a) = k by omega] at this

private theorem Fifty.c0 : (List.range 10).all (fun i => Fifty.cert.checkPhase (0 + i)) = true := by
  decide +kernel
private theorem Fifty.c1 : (List.range 10).all (fun i => Fifty.cert.checkPhase (10 + i)) = true := by
  decide +kernel
private theorem Fifty.c2 : (List.range 10).all (fun i => Fifty.cert.checkPhase (20 + i)) = true := by
  decide +kernel
private theorem Fifty.c3 : (List.range 10).all (fun i => Fifty.cert.checkPhase (30 + i)) = true := by
  decide +kernel
private theorem Fifty.c4 : (List.range 10).all (fun i => Fifty.cert.checkPhase (40 + i)) = true := by
  decide +kernel

theorem Fifty.valid : Fifty.cert.Valid := by
  refine ⟨by decide +kernel, fun k hk => ?_⟩
  have hk : k < 50 := hk
  obtain h | h | h | h | h : k < 10 ∨ (10 ≤ k ∧ k < 20) ∨ (20 ≤ k ∧ k < 30) ∨ (30 ≤ k ∧ k < 40) ∨ 40 ≤ k := by
    omega
  · exact Fifty.part 0 Fifty.c0 (by omega) (by omega)
  · exact Fifty.part 10 Fifty.c1 (by omega) (by omega)
  · exact Fifty.part 20 Fifty.c2 (by omega) (by omega)
  · exact Fifty.part 30 Fifty.c3 (by omega) (by omega)
  · exact Fifty.part 40 Fifty.c4 (by omega) (by omega)

theorem Fifty.describes : Fifty.cert.Describes periodFifty := fun k => by
  have h : ∀ i < 50, periodFifty i = (Fifty.cert.phase i).kind := by decide +kernel
  have e : periodFifty k = periodFifty (k % 50) := by simp [periodFifty]
  rw [e, h _ (Nat.mod_lt _ (by decide))]
  exact congrArg Phase.kind (Cert.phase_mod (C := Fifty.cert) k)

theorem Fifty.start_ok : Fifty.cert.checkStart 0 65537 65536 65536 = true := by decide +kernel

private theorem Fifty.bound {n b q : Nat} (hx : Fifty.cert.final n (2 ^ b) q 1 = true) {f g : Int}
    (hi : Input b f g) :
    |(run periodFifty (start f g) n).f| < q ∨ |(run periodFifty (start f g) n).g| < (1 : ℕ) :=
  Cert.input_final Fifty.valid Fifty.describes Fifty.start_ok hx hi

/-- STATUS: rule of period 50, 521-bit inputs: `g = 0` after 1390 or more steps. -/
theorem periodFifty_521_zero {f g : Int} (hi : Input 521 f g) {n : Nat} (hn : 1390 ≤ n) :
    (run periodFifty (start f g) n).g = 0 :=
  (run_of_g_zero _ _ hn <| g_zero_of_lt_one hi.odd (Fifty.bound (by decide +kernel) hi)).1

/-- STATUS: rule of period 50, coprime 521-bit inputs: `f = ±1` after 1388 or more steps. -/
theorem periodFifty_521_unit {f g : Int} (hi : Input 521 f g) (hc : Int.gcd f g = 1) {n : Nat}
    (hn : 1388 ≤ n) : (run periodFifty (start f g) n).f = 1 ∨ (run periodFifty (start f g) n).f = -1 := by
  refine unit_of_lt_three hi.odd hc ?_
  rcases lt_or_ge n 1390 with h | h
  · have : ∀ i < 1390 - 1388, Fifty.cert.final (1388 + i) (2 ^ 521) 3 1 = true := by decide +kernel
    have := this (n - 1388) (by omega)
    rw [show 1388 + (n - 1388) = n by omega] at this
    exact or_zero (Fifty.bound this hi)
  · exact .inr (periodFifty_521_zero hi h)

/-- STATUS: rule of period 50, 384-bit inputs: `g = 0` after 1025 or more steps. -/
theorem periodFifty_384_zero {f g : Int} (hi : Input 384 f g) {n : Nat} (hn : 1025 ≤ n) :
    (run periodFifty (start f g) n).g = 0 :=
  (run_of_g_zero _ _ hn <| g_zero_of_lt_one hi.odd (Fifty.bound (by decide +kernel) hi)).1

/-- STATUS: rule of period 50, coprime 384-bit inputs: `f = ±1` after 1023 or more steps. -/
theorem periodFifty_384_unit {f g : Int} (hi : Input 384 f g) (hc : Int.gcd f g = 1) {n : Nat}
    (hn : 1023 ≤ n) : (run periodFifty (start f g) n).f = 1 ∨ (run periodFifty (start f g) n).f = -1 := by
  refine unit_of_lt_three hi.odd hc ?_
  rcases lt_or_ge n 1025 with h | h
  · have : ∀ i < 1025 - 1023, Fifty.cert.final (1023 + i) (2 ^ 384) 3 1 = true := by decide +kernel
    have := this (n - 1023) (by omega)
    rw [show 1023 + (n - 1023) = n by omega] at this
    exact or_zero (Fifty.bound this hi)
  · exact .inr (periodFifty_384_zero hi h)

end NistP.Inversion
