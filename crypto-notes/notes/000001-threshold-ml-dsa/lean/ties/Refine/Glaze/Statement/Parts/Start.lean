import Refine.Glaze.Statement.Parts.Listed
/-! # The starting values of Newton's steps (check::start) -/
noncomputable section
namespace Refine.Glaze.Start
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical Finset
open _root_.Glaze (value)
open Nonce (wideOf)
open Listed (cosine atRoot)

abbrev Wide := Fin 256 → ℤ
def within (x low high : ℤ) : ℤ := min (max x low) high
variable (rooted : Bool) (a : Wide)
/-- The self-adjoint part of a, with 56 bits after the point. -/
def half (t : ℕ) : ℤ :=
  within (if t = 0 then a 0 / 2 ^ 40 else a (.ofNat 256 t) / 2 ^ 41 - a (.ofNat 256 (256 - t)) / 2 ^ 41) (-2 ^ 58) (2 ^ 58)
/-- The inverse of the value at root z, or of its square root, with 48 bits after the point, and zero below 2^-20. -/
def image (z : ℕ) : ℤ :=
  let v := within (atRoot (half a) z / 2 ^ 40) (2 ^ 44) (2 ^ 66)
  if atRoot (half a) z < 2 ^ 84 then 0 else 2 ^ 48 * 2 ^ 64 / if rooted then (v * 2 ^ 64).sqrt else v
def back (t : ℕ) : ℤ := (∑ z ∈ range 128, image rooted a z * cosine t z) / 2 ^ 7
def start : Wide := fun t => if t.val < 128 then back rooted a t else if t.val = 128 then 0 else -back rooted a (256 - t)
def reciprocal : Wide → Wide := start false
def root : Wide → Wide := start true

/-- **The two calls return on each input**, and give these values. -/
def Computes : Prop := ∀ [Ext] a,
  key.start_reciprocal a ⦃ r => ((wideOf r)[·]) = reciprocal ((wideOf a)[·]) ⦄ ∧ key.start_root a ⦃ r => ((wideOf r)[·]) = root ((wideOf a)[·]) ⦄
/-- **The starts have 21 bits** where the real parts of the values lie in [2^-11, 2.5], and for the root in [2^-19, 2.5]. -/
def Sharp : Prop := ∀ a : Wide, let v (a : Wide) := value fun t => a t / 2 ^ 96
  ((∀ j, 2⁻¹ ^ 11 ≤ (v a j).re ∧ (v a j).re ≤ 2.5) → ∀ j, ‖(v a j).re * v (reciprocal a) j - 1‖ ≤ 2⁻¹ ^ 21) ∧
  ((∀ j, 2⁻¹ ^ 19 ≤ (v a j).re ∧ (v a j).re ≤ 2.5) → ∀ j, ‖√(v a j).re * v (root a) j - 1‖ ≤ 2⁻¹ ^ 21)

def Claim : Prop := Computes ∧ Sharp

end Refine.Glaze.Start
