import NistP.Spec.Params
import NistP.Spec.Short
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A prime-order curve with `a = -3`

`Curve` bundles the numbers with the facts about them that everything else uses.
`NistP.Spec.P521` and `NistP.Spec.P384` prove these facts for the two curves.
-/
namespace NistP

/-- Parameters of a curve `y^2 = x^3 - 3x + b` over a prime field with `p = 3 mod 4`, whose points form a
group of prime order `n < p` of the same bit length as `p`, with a finite base point. -/
structure Curve extends Params where
  p_prime : p.Prime
  n_prime : n.Prime
  p_mod_four : p % 4 = 3
  p_lower : 2 ^ (bits - 1) < p
  p_upper : p < 2 ^ bits
  n_lower : 2 ^ (bits - 1) < n
  n_lt_p : n < p
  bits_large : 256 ≤ bits
  bits_le : bits ≤ 8 * bytes
  b_lt : b < p
  gx_lt : gx < p
  gy_lt : gy < p
  disc_ne : (4 * (-3) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0
  g_nonsingular : (short (-3 : ZMod p) b).Nonsingular gx gy
  card_eq : Nat.card (Pt (-3 : ZMod p) b) = n

namespace Curve
variable (C : Curve)

instance : Fact C.p.Prime := ⟨C.p_prime⟩
instance : Fact C.n.Prime := ⟨C.n_prime⟩

/-- The base field. -/
abbrev F := ZMod C.p
/-- Scalars. -/
abbrev S := ZMod C.n
/-- The group of points. -/
abbrev Point := Pt (-3 : C.F) (C.b : C.F)
/-- The base point. -/
def G : C.Point := .some C.gx C.gy C.g_nonsingular

theorem G_isAff : IsAff C.G (C.gx : C.F) (C.gy : C.F) := ⟨_, rfl⟩

theorem G_ne_zero : C.G ≠ 0 := C.G_isAff.ne_zero

instance : Finite C.Point := Nat.finite_of_card_ne_zero (by rw [C.card_eq]; exact C.n_prime.ne_zero)

/-- Every point but the point at infinity has order `n`. -/
theorem addOrderOf_eq {P : C.Point} (h : P ≠ 0) : addOrderOf P = C.n := by
  have hd : addOrderOf P ∣ C.n := C.card_eq ▸ addOrderOf_dvd_natCard P
  rcases (Nat.dvd_prime C.n_prime).1 hd with h1 | h1
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 h1) h
  · exact h1

theorem n_smul (P : C.Point) : C.n • P = 0 := C.card_eq ▸ card_nsmul_eq_zero'

theorem zsmul_eq_zero_iff {P : C.Point} (h : P ≠ 0) (k : ℤ) : k • P = 0 ↔ (C.n : ℤ) ∣ k := by
  rw [← C.addOrderOf_eq h, addOrderOf_dvd_iff_zsmul_eq_zero]

end Curve
end NistP
