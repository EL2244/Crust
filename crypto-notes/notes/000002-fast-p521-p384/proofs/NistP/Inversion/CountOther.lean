import NistP.Inversion.CountBack
import NistP.Inversion.CountDataOne
import NistP.Inversion.CountDataSub

/-!
# Upper bounds for two slower rules

For the original rule Bernstein and Yang (ePrint 2019/266, Theorem 11.2) prove `⌊(49 d + 57) / 17⌋` steps
(`d ≥ 46`; 741 for 256 bits) for a larger set of inputs, and remark that their technique cannot give a slope
below 2.82833…; the slope below is `99/35 = 2.82857`.  The formula of safegcd-bounds (Wuille), checked there up to
6606 bits, gives 724, 1087 and 1474 steps for 256, 384 and 521 bits.
-/
namespace NistP.Inversion

theorem One.valid : One.cert.Valid := .of_check (by decide +kernel)

theorem One.describes : One.cert.Describes oneDelta := fun k => by
  simp [Cert.phase, One.cert, Nat.mod_one]; rfl

theorem One.start_ok : One.cert.checkStart 0 65537 65536 65536 = true := by decide +kernel

/-- STATUS: original divsteps (`δ = 1` at the start), odd `f ≤ 2^b` and `0 ≤ g ≤ f (1 + 2^-16)`: `g = 0`
after `n` steps whenever `99 b + 1 ≤ 35 n` (725, 1087, 1474 steps for 256, 384, 521 bits). -/
theorem oneDelta_zero {b n : Nat} (h : 99 * b + 1 ≤ 35 * n) {f g : Int} (hi : Input b f g) :
    (run oneDelta (start f g) n).g = 0 :=
  g_zero_of_lt_one hi.odd <|
    Cert.input_bound One.valid One.describes One.start_ok (X := 35) (Y := 99) (Z := 0) (W := 1)
      (u := 1001) (d := 1000) (by decide +kernel) (by omega) hi

/-- STATUS: original divsteps, 256-bit inputs: `g = 0` after 724 or more steps. -/
theorem oneDelta_256_zero {f g : Int} (hi : Input 256 f g) {n : Nat} (hn : 724 ≤ n) :
    (run oneDelta (start f g) n).g = 0 :=
  (run_of_g_zero _ _ hn <| g_zero_of_or hi.odd <|
    Cert.input_sweeps One.valid One.describes One.start_ok hi (k := 3) (d := 100) (by decide)
      (by decide +kernel)).1

theorem Sub.valid : Sub.cert.Valid := .of_check (by decide +kernel)

theorem Sub.describes : Sub.cert.Describes alwaysSubtract := fun k => by
  simp [Cert.phase, Sub.cert, Nat.mod_one]; rfl

theorem Sub.start_ok : Sub.cert.checkStart 0 65537 65536 65536 = true := by decide +kernel

/-- STATUS: always-subtract rule, same inputs: `g = 0` after `n` steps whenever `16 b + 1 ≤ 5 n`
(1229 and 1668 steps for 384 and 521 bits). -/
theorem alwaysSubtract_zero {b n : Nat} (h : 16 * b + 1 ≤ 5 * n) {f g : Int} (hi : Input b f g) :
    (run alwaysSubtract (start f g) n).g = 0 :=
  g_zero_of_lt_one hi.odd <|
    Cert.input_bound Sub.valid Sub.describes Sub.start_ok (X := 5) (Y := 16) (Z := 0) (W := 1)
      (u := 1001) (d := 1000) (by decide +kernel) (by omega) hi

end NistP.Inversion
