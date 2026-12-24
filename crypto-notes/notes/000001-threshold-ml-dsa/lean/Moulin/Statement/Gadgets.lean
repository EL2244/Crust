import Moulin.Statement.Field
import Common.Dist
/-! # Secret signs, secret trits and the key

Preprocessing gives shared random values and their products. A uniform secret sign comes from one opened square, and a
uniform secret trit in `{-1, 0, 1}` from one opened cube. Both are linear in shared values once the opened value is known.
Two trits give one coefficient of the key, with the distribution of FIPS 204. The claims below speak of the values
given all that the gadget opens. -/
noncomputable section
namespace Moulin.Gadgets
open Classical Common

/-- The square root below `P/2`. It is a function of the public value `y` alone. -/
def root (y : Fp) : Fp := epsilon fun s => 2 * s.val < P ∧ s * s = y
/-- The sign of the source `a`, whose square `y` is open. -/
def signOf (y a : Fp) : Fp := (root y)⁻¹ * a
/-- A primitive cube root of unity. -/
def unity : Fp := 15615747618011
/-- The cube root that all parties take. Three times the exponent is 1 modulo `(P - 1)/3`. -/
def cubeRoot (y : Fp) : Fp := y ^ 3661460056747
/-- The trit of the source `a`, whose square `b` stays shared and whose cube `y` is open. It maps the cube roots of unity
`1, unity, unity^2` to `0, 1, -1`. -/
def tritOf (y a b : Fp) : Fp := (unity - unity ^ 2)⁻¹ * ((cubeRoot y)⁻¹ * a - (cubeRoot y)⁻¹ ^ 2 * b)
/-- Each coefficient of `s₁` and `s₂` has two trits. -/
abbrev Place := (Fin (5 * 256) ⊕ Fin (6 * 256)) × Fin 2
/-- A trit, from its number. -/
def trit (e : Fin 3) : ℤ := e.val - 1
/-- A coefficient is the first trit plus three times the second. -/
def keyOf (e : Place → Fin 3) : Pair :=
  (fun i => trit (e (.inl i, 0)) + 3 * trit (e (.inl i, 1)), fun i => trit (e (.inr i, 0)) + 3 * trit (e (.inr i, 1)))

/-- **Signs.** Given an opened square other than 0, the sign is uniform on `{1, -1}`. -/
def Sign : Prop := ∀ y : Fp, y ≠ 0 → IsSquare y →
  (given (unif Fp) fun a => a * a = y).map (signOf y) = (unif Bool).map fun b => if b then 1 else -1
/-- **Trits.** The parties hold `a`, `l`, `a^2` and `l a`. They open `t = a^2 - l` and then `y = t a + l a`, which is `a^3`.
Given both values, with `y` a cube other than 0, the trit is uniform. -/
def Trit : Prop := ∀ t y : Fp, y ≠ 0 → (∃ a, a ^ 3 = y) →
  (given (unif (Fp × Fp)) fun (a, l) => a ^ 2 - l = t ∧ t * a + l * a = y).map (fun (a, _) => tritOf y a (a ^ 2)) =
    (unif (Fin 3)).map fun e => (trit e : Fp)
/-- **The key.** Uniform trits give the key distribution of ML-DSA-65 exactly. This is the key before the tests of key
generation, which refuse about 4% of the keys. -/
def Key : Prop := (unif (Place → Fin 3)).map keyOf = Stock.key
def Claim : Prop := Sign ∧ Trit ∧ Key
end Moulin.Gadgets
