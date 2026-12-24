import NistP.Spec.Prime

/-!
# From numerical checks to the facts about a curve

Given that `n` is prime, one scalar multiplication, `(n - 1) G = -G` modulo `p`, shows both that `p` is
prime and that `G` has order `n`. A second one, on a point of the quadratic twist, excludes `2 n` as
the number of points. HOL Light (EC/nistp384.ml) uses the same bound `2 p + 1 < 3 n` and excludes
`2 n` by showing that the cubic has no root.
-/
namespace NistP.Params
variable (c : Params)

/-- The checks; `(tx, ty)` is a point of the twist `y^2 = x^3 - 3x - b`. -/
def check (tx ty : ℕ) : Bool :=
  Nat.beq (c.p % 4) 3 && Nat.blt (2 * c.p + 1) (3 * c.n) &&
  !Nat.beq (27 * c.b * c.b % c.p) (108 % c.p) &&
  Nat.beq ((c.gy * c.gy + 3 * c.gx) % c.p) ((c.gx * c.gx * c.gx + c.b) % c.p) &&
  ecppStep c.p (c.p - 3) c.gx c.gy c.n &&
  Nat.beq ((ty * ty + 3 * tx + c.b) % c.p) (tx * tx * tx % c.p) &&
  Nat.beq (Nat.gcd (2 * ty) c.p) 1 &&
  isMulFinite c.p (c.p - 3) (2 * c.p + 2 - 2 * c.n) tx ty

variable {c}

theorem check_sound {tx ty : ℕ} (hn : c.n.Prime) (h : c.check tx ty = true) :
    c.p.Prime ∧ (4 * (-3) ^ 3 + 27 * (c.b : ZMod c.p) ^ 2) ≠ 0 ∧
      (short (-3 : ZMod c.p) c.b).Nonsingular c.gx c.gy ∧
      Nat.card (Pt (-3 : ZMod c.p) c.b) = c.n := by
  simp only [check, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h4, h3⟩, hd⟩, hg⟩, hs⟩, ht⟩, hgcd⟩, hm⟩ := h
  have hp := ecppStep_sound hs hn
  have := Fact.mk hp
  have h0 : (c.p : ZMod c.p) = 0 := ZMod.natCast_self _
  have ha : ((c.p - 3 : ℕ) : ZMod c.p) = -3 := by
    rw [Nat.cast_sub (by omega), h0]; simp
  have hd' : (4 * (-3) ^ 3 + 27 * (c.b : ZMod c.p) ^ 2) ≠ 0 := by
    intro e
    have : ((27 * c.b * c.b : ℕ) : ZMod c.p) = (108 : ℕ) := by push_cast; linear_combination e
    rw [ZMod.natCast_eq_natCast_iff'] at this
    rw [this, Nat.beq_refl] at hd
    cases hd
  have hg := (ZMod.natCast_eq_natCast_iff' _ _ _).2 hg
  have ht := (ZMod.natCast_eq_natCast_iff' _ _ _).2 ht
  push_cast at hg ht
  simp only [ecppStep, Bool.and_eq_true] at hs
  obtain ⟨hG, hnG⟩ := isOrder_sound h0 ha (b := c.b) (by linear_combination hg) hs.2
  have hT : (short (-3 : ZMod c.p) (-c.b)).Nonsingular tx ty :=
    nonsingular_of_two_mul_ne_zero (by linear_combination ht)
      (by exact_mod_cast cast_ne_zero_of_gcd h0 hgcd)
  exact ⟨hp, hd', hG, card_eq_of_twist h4 hd' hn h3
    (WeierstrassCurve.Affine.Point.some_ne_zero hG) hnG (isMulFinite_sound h0 ha ⟨hT, rfl⟩ hm)⟩

end NistP.Params
