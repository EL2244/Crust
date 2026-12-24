import NistP.Inversion.HullSound
import NistP.Inversion.CountDataHalf
import NistP.Spec.Params

/-!
# How many half-delta divsteps suffice

One certificate (548 slabs, rate `L = 1.351077`) covers all sizes: for `b`-bit inputs `g = 0` after
`⌈(129 b + 1) / 56⌉` steps, and `|f| = 1` or `g = 0` after `⌈(129 b - 110) / 56⌉` steps, two fewer for
256, 384 and 521 bits.  An inversion needs only the latter. For 256, 384 and 521 bits the first bound
gives 590, 885 and 1201, as does the bound `(9437 b + 1) / 4096` (rounded up) of Bernstein et al., EUROCRYPT 2026, Theorem 1; see
also `⌊(45907 b + 26313) / 19929⌋` in ePrint 2021/549 (591, 885, 1201).  The inputs may exceed the
modulus a little (`g ≤ f (1 + 2^-16)`), which covers unreduced `b`-bit inputs for the primes and group
orders of P-384 and P-521.
-/
namespace NistP.Inversion

/-- The inputs: `f` odd, `0 ≤ f ≤ 2^b`, `0 ≤ g ≤ f (1 + 2^-16)`. -/
structure Input (b : Nat) (f g : Int) : Prop where
  odd : f % 2 = 1
  f_le : f ≤ 2 ^ b
  g_nonneg : 0 ≤ g
  g_le : 65536 * g ≤ 65537 * f

theorem Input.of_le {b : Nat} {f g : Int} (hf : f % 2 = 1) (h0 : 0 ≤ g) (hg : g ≤ f) (hM : f ≤ 2 ^ b) :
    Input b f g := ⟨hf, hM, h0, by omega⟩

theorem Input.f_nonneg {b : Nat} {f g : Int} (h : Input b f g) : 0 ≤ f := by
  have := h.g_nonneg; have := h.g_le; omega

/-- `linear_sound` for the standard inputs. -/
theorem Cert.input_bound {C : Cert} (hC : C.Valid) {r : Rule} (hr : C.Describes r)
    (hs : C.checkStart 0 65537 65536 65536 = true) {X Y Z W u d q q' : Nat}
    (hl : C.linear 65536 65536 X Y Z W u d q q' = true) {b n : Nat} (h : Y * b + W ≤ X * n + Z)
    {f g : Int} (hi : Input b f g) :
    |(run r (start f g) n).f| < q ∨ |(run r (start f g) n).g| < q' :=
  Cert.linear_sound hC hr hs hl h hi.odd hi.f_nonneg hi.f_le (by have := hi.g_nonneg; omega) hi.g_le

/-- `final_sound` for the standard inputs. -/
theorem Cert.input_final {C : Cert} (hC : C.Valid) {r : Rule} (hr : C.Describes r)
    (hs : C.checkStart 0 65537 65536 65536 = true) {n b q q' : Nat}
    (hx : C.final n (2 ^ b) q q' = true) {f g : Int} (hi : Input b f g) :
    |(run r (start f g) n).f| < q ∨ |(run r (start f g) n).g| < q' :=
  Cert.final_sound hC hr hs (by decide) (by positivity) hx hi.odd hi.f_nonneg
    (by exact_mod_cast hi.f_le) (by have := hi.g_nonneg; omega) hi.g_le

theorem or_zero {a g : Int} {q : Nat} (h : |a| < q ∨ |g| < (1 : ℕ)) : |a| < q ∨ g = 0 :=
  h.imp_right fun h => by simpa using h

/-- An odd number is not zero. -/
theorem g_lt_of_lt_one {r : Rule} {s : State} (hf : s.f % 2 = 1) {n q : Nat}
    (h : |(run r s n).f| < (1 : ℕ) ∨ |(run r s n).g| < q) : |(run r s n).g| < q := by
  refine h.resolve_left fun h => ?_
  have := run_odd r s hf n
  rw [abs_lt] at h; omega

theorem g_zero_of_lt_one {r : Rule} {s : State} (hf : s.f % 2 = 1) {n : Nat}
    (h : |(run r s n).f| < (1 : ℕ) ∨ |(run r s n).g| < (1 : ℕ)) : (run r s n).g = 0 := by
  simpa using g_lt_of_lt_one hf h

/-- For coprime inputs "`|f| < 3` or `g = 0`" means `f = ±1`. -/
theorem unit_of_lt_three {r : Rule} {s : State} (hf : s.f % 2 = 1) (hc : Int.gcd s.f s.g = 1) {n : Nat}
    (h : |(run r s n).f| < (3 : ℕ) ∨ (run r s n).g = 0) : (run r s n).f = 1 ∨ (run r s n).f = -1 := by
  have := run_odd r s hf n
  rcases h with h | h
  · rw [abs_lt] at h; omega
  · have := natAbs_f_of_g_zero r s hf n h
    omega

theorem Half.valid : Half.cert.Valid := .of_check (by decide +kernel)

theorem Half.describes : Half.cert.Describes halfDelta := fun k => by
  simp [Cert.phase, Half.cert, Nat.mod_one]; rfl

theorem Half.start_ok : Half.cert.checkStart 0 65537 65536 65536 = true := by decide +kernel

/-- STATUS: half-delta rule, any bit length `b`, odd `f ≤ 2^b` and `0 ≤ g ≤ f (1 + 2^-16)`: `g = 0`
after `n` steps whenever `129 b + 1 ≤ 56 n`. -/
theorem halfDelta_zero {b n : Nat} (h : 129 * b + 1 ≤ 56 * n) {f g : Int} (hi : Input b f g) :
    (run halfDelta (start f g) n).g = 0 :=
  g_zero_of_lt_one hi.odd <|
    Cert.input_bound Half.valid Half.describes Half.start_ok (X := 56) (Y := 129) (Z := 0) (W := 1)
      (u := 1001) (d := 1000) (by decide +kernel) (by omega) hi

/-- STATUS: half-delta rule, same inputs: `|f| < 3` or `g = 0` after `n` steps whenever `129 b ≤ 56 n + 110`. -/
theorem halfDelta_small {b n : Nat} (h : 129 * b ≤ 56 * n + 110) {f g : Int} (hi : Input b f g) :
    |(run halfDelta (start f g) n).f| < (3 : ℕ) ∨ (run halfDelta (start f g) n).g = 0 :=
  or_zero <|
    Cert.input_bound Half.valid Half.describes Half.start_ok (X := 56) (Y := 129) (Z := 110) (W := 0)
      (u := 5535) (d := 10000) (by decide +kernel) (by omega) hi

/-- STATUS: half-delta rule, coprime inputs of `b` bits: `f = ±1` after `n` steps whenever
`129 b ≤ 56 n + 110`. -/
theorem halfDelta_unit {b n : Nat} (h : 129 * b ≤ 56 * n + 110) {f g : Int} (hi : Input b f g)
    (hc : Int.gcd f g = 1) :
    (run halfDelta (start f g) n).f = 1 ∨ (run halfDelta (start f g) n).f = -1 :=
  unit_of_lt_three hi.odd hc (halfDelta_small h hi)

/-- STATUS: half-delta rule, every odd `f` and `0 ≤ g ≤ f ≤ 2^521`: `g = 0` after 1201 or more steps. -/
theorem halfDelta_521_zero (f g : Int) (hf : f % 2 = 1) (h0 : 0 ≤ g) (hg : g ≤ f) (hM : f ≤ 2 ^ 521)
    (n : Nat) (hn : 1201 ≤ n) : (run halfDelta (start f g) n).g = 0 :=
  halfDelta_zero (b := 521) (by omega) (.of_le hf h0 hg hM)

/-- STATUS: half-delta rule, coprime odd `f` and `0 ≤ g ≤ f ≤ 2^521`: `f = ±1` after 1199 or more steps. -/
theorem halfDelta_521_unit (f g : Int) (hf : f % 2 = 1) (h0 : 0 ≤ g) (hg : g ≤ f) (hM : f ≤ 2 ^ 521)
    (hc : Int.gcd f g = 1) (n : Nat) (hn : 1199 ≤ n) :
    (run halfDelta (start f g) n).f = 1 ∨ (run halfDelta (start f g) n).f = -1 :=
  halfDelta_unit (b := 521) (by omega) (.of_le hf h0 hg hM) hc

/-- STATUS: half-delta rule, every odd `f` and `0 ≤ g ≤ f ≤ 2^384`: `g = 0` after 885 or more steps. -/
theorem halfDelta_384_zero (f g : Int) (hf : f % 2 = 1) (h0 : 0 ≤ g) (hg : g ≤ f) (hM : f ≤ 2 ^ 384)
    (n : Nat) (hn : 885 ≤ n) : (run halfDelta (start f g) n).g = 0 :=
  halfDelta_zero (b := 384) (by omega) (.of_le hf h0 hg hM)

/-- STATUS: half-delta rule, coprime odd `f` and `0 ≤ g ≤ f ≤ 2^384`: `f = ±1` after 883 or more steps. -/
theorem halfDelta_384_unit (f g : Int) (hf : f % 2 = 1) (h0 : 0 ≤ g) (hg : g ≤ f) (hM : f ≤ 2 ^ 384)
    (hc : Int.gcd f g = 1) (n : Nat) (hn : 883 ≤ n) :
    (run halfDelta (start f g) n).f = 1 ∨ (run halfDelta (start f g) n).f = -1 :=
  halfDelta_unit (b := 384) (by omega) (.of_le hf h0 hg hM) hc

/-! ## Signed inputs cost one more step for 256, 384 and 521 bits -/

theorem Half.start_signed : Half.cert.checkStart (-10000) 10000 10000 14491 = true := by decide +kernel

/-- STATUS: half-delta rule, odd `f ≤ 2^b` and `|g| ≤ f`: `g = 0` whenever `129 b + 70 ≤ 56 n`
(591, 886, 1202 steps for 256, 384, 521 bits). -/
theorem halfDelta_signed_zero {b n : Nat} (h : 129 * b + 70 ≤ 56 * n) {f g : Int} (hf : f % 2 = 1)
    (hg : |g| ≤ f) (hM : f ≤ 2 ^ b) : (run halfDelta (start f g) n).g = 0 := by
  rw [abs_le] at hg
  exact g_zero_of_lt_one hf <|
    Cert.linear_sound Half.valid Half.describes Half.start_signed (X := 56) (Y := 129) (Z := 0) (W := 70)
      (u := 1001) (d := 1000) (by decide +kernel) (by omega) hf (by omega) hM (by omega) (by omega)

/-- STATUS: half-delta rule, coprime odd `f ≤ 2^b` and `|g| ≤ f`: `f = ±1` whenever `129 b ≤ 56 n + 41`
(589, 884, 1200 steps). -/
theorem halfDelta_signed_unit {b n : Nat} (h : 129 * b ≤ 56 * n + 41) {f g : Int} (hf : f % 2 = 1)
    (hg : |g| ≤ f) (hM : f ≤ 2 ^ b) (hc : Int.gcd f g = 1) :
    (run halfDelta (start f g) n).f = 1 ∨ (run halfDelta (start f g) n).f = -1 := by
  rw [abs_le] at hg
  exact unit_of_lt_three hf hc <| or_zero <|
    Cert.linear_sound Half.valid Half.describes Half.start_signed (X := 56) (Y := 129) (Z := 41) (W := 0)
      (u := 5530) (d := 10000) (by decide +kernel) (by omega) hf (by omega) hM (by omega) (by omega)

/-! ## The four moduli, with unreduced inputs -/

theorem input_p521 {g : Int} (h0 : 0 ≤ g) (hg : g ≤ 2 ^ 521) : Input 521 params521.p g :=
  ⟨by decide +kernel, by decide +kernel, h0,
    le_trans (by omega : 65536 * g ≤ 65536 * 2 ^ 521) (by decide +kernel)⟩

theorem input_n521 {g : Int} (h0 : 0 ≤ g) (hg : g ≤ 2 ^ 521) : Input 521 params521.n g :=
  ⟨by decide +kernel, by decide +kernel, h0,
    le_trans (by omega : 65536 * g ≤ 65536 * 2 ^ 521) (by decide +kernel)⟩

theorem input_p384 {g : Int} (h0 : 0 ≤ g) (hg : g ≤ 2 ^ 384) : Input 384 params384.p g :=
  ⟨by decide +kernel, by decide +kernel, h0,
    le_trans (by omega : 65536 * g ≤ 65536 * 2 ^ 384) (by decide +kernel)⟩

theorem input_n384 {g : Int} (h0 : 0 ≤ g) (hg : g ≤ 2 ^ 384) : Input 384 params384.n g :=
  ⟨by decide +kernel, by decide +kernel, h0,
    le_trans (by omega : 65536 * g ≤ 65536 * 2 ^ 384) (by decide +kernel)⟩

end NistP.Inversion
