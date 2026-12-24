import RobustTools.Proof.Keys

/-! # A control on values: the power of two in accounts

Four holders have the points `0, 1, ω, 1 + ω` in the Galois rings of degree 2 over the values modulo `2^16` and `2^17`, and `f = 1`. A point modulo `2^16` is lifted
coordinate by coordinate. -/
noncomputable section
namespace RobustTables.Witness
open SeedEngine (Points)
open RobustTools (Lies)
open Polynomial
namespace Doubling

/-- The values modulo `n` with a root `ω` of `X² + X + 1`. -/
abbrev Gal (n : ℕ) := QuadraticAlgebra (ZMod n) (-1) (-1)
def spot (n : ℕ) : Fin 4 → Gal n := ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩]
theorem apart₁ : ∀ j l : Fin 4, j ≠ l → ∃ u ∈ ([⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩, ⟨87382, 43691⟩, ⟨43690, 87381⟩] : List (Gal (2 ^ 17))),
    (spot _ j - spot _ l) * u = 1 := by decide +kernel
/-- The reduction modulo `2^16`. -/
def down : Gal (2 ^ 17) →+* Gal (2 ^ 16) where
  toFun z := ⟨ZMod.castHom (by decide : 2 ^ 16 ∣ 2 ^ 17) _ z.re, ZMod.castHom (by decide : 2 ^ 16 ∣ 2 ^ 17) _ z.im⟩
  map_one' := by ext <;> simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero]
  map_zero' := by ext <;> simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero]
  map_add' x y := by ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
  map_mul' x y := by ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, map_neg, map_one]
/-- The lift of a point, by the least values of its coordinates. -/
def lift (z : Gal (2 ^ 16)) : Gal (2 ^ 17) := ⟨z.re.val, z.im.val⟩
theorem down_lift (z : Gal (2 ^ 16)) : down (lift z) = z := by
  ext <;> simp only [down, lift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_natCast, ZMod.natCast_zmod_val]
theorem down_spot (j : Fin 4) : down (spot _ j) = spot _ j := by revert j; decide +kernel
/-- The points of the holders in both rings. -/
def wide : Points (Fin 4) (Gal (2 ^ 17)) := ⟨spot _, fun j l h => let ⟨_, _, e⟩ := apart₁ j l h; .of_mul_eq_one _ e⟩
def narrow : Points (Fin 4) (Gal (2 ^ 16)) := ⟨spot _, fun j l h => by
  have := (wide.apart j l h).map down
  rwa [map_sub, show wide.x = spot _ from rfl, down_spot, down_spot] at this⟩
theorem twice_zero {x : ZMod (2 ^ 17)} (h : ZMod.castHom (by decide : 2 ^ 16 ∣ 2 ^ 17) (ZMod (2 ^ 16)) x = 0) : 2 * x = 0 := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨k, e⟩ := h
  rw [← ZMod.natCast_zmod_val x, e, show (2 : ZMod (2 ^ 17)) = (2 : ℕ) from rfl, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact ⟨k, by ring⟩
end Doubling
open Doubling

/-- **The power of two is needed.** Twice the lifts of points on a line modulo `2^16` lie on a line modulo `2^17`. The lifts themselves need not: the points of `ω X`
lie on a line, and their lifts lie on none. -/
theorem doubling_needed : (∀ y, Lies narrow Set.univ 1 y → Lies wide Set.univ 1 fun l => 2 * lift (y l)) ∧
    ∃ y, Lies narrow Set.univ 1 y ∧ ¬ Lies wide Set.univ 1 fun l => lift (y l) := by
  refine ⟨fun y h => RobustTools.Proof.scaled _ _ _ wide narrow down 2 (fun z => ⟨_, down_lift z⟩) down_spot (fun z e => ?_) _ _ _
    (by simpa only [down_lift] using h), fun l => ⟨0, 1⟩ * spot _ l, ⟨C ⟨0, 1⟩ * X, by compute_degree, fun l _ => by simp [narrow]⟩, fun ⟨g, d, e⟩ => ?_⟩
  · rw [two_mul]
    ext
    · exact (two_mul _).symm.trans (twice_zero (congrArg QuadraticAlgebra.re e))
    · exact (two_mul _).symm.trans (twice_zero (congrArg QuadraticAlgebra.im e))
  · have a := e 0 trivial; have b := e 1 trivial; have c := e 2 trivial
    rw [eq_X_add_C_of_natDegree_le_one d] at a b c
    simp only [eval_add, eval_mul, eval_C, eval_X] at a b c
    have z : wide.x 0 = 0 := by decide +kernel
    have o : wide.x 1 = 1 := by decide +kernel
    rw [z, mul_zero, zero_add] at a
    rw [o, mul_one, a, ← eq_sub_iff_add_eq] at b
    rw [a, b] at c
    exact absurd c (by decide +kernel)

end RobustTables.Witness
