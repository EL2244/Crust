import Refine.PingoHelped.Statement.Rows
import Refine.Pingo.Statement.Shape
/-! # The key check of pingo on these rows

shape computes the model's program Shape, with the narrower tests of specs/pingo.md, at each scale D from 2 to 2^16. The scales D of the keys in Table 2 of
specs/glaze-helped.md lie in this range. -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open _root_.Pingo Refine.Pingo
open _root_.Pingo.Squares (shaped Spread)
open _root_.Pingo.Relation (spin)
open Coin (Row)

def Scale (D : ℤ) : Prop := 2 ≤ D ∧ D ≤ 2 ^ 16
def Ranged (D : ℤ) (x : Fin 11 → Fin 256 → ℤ) : Prop := ∀ j t, |x j t| ≤ (if j.val < 5 then 128 else 32) * D
/-- kappa, or the test that fails. -/
def checked (r : Row) (D : ℤ) (x : Fin 11 → Fin 256 → ℤ) : Except glaze.key.KeyCheck (Fin 128 → ℤ) := let κ := shaped r x D
  if ¬ Ranged D x ∨ ∃ t, 2 ^ 18 < |κ t| then .error .Range else if Spread r κ then .ok κ else .error .Pad
def shapeOf (r : Row) (D : ℤ) (x : Fin 11 → Fin 256 → ℤ) (κ : Fin 128 → ℤ) : Shaped := ⟨D, x, Scores.inv κ, Scores.phi r D x κ⟩

/-- s holds S in the ranges of the products, and on latents of norm below 2^85 and draws in the range of the sampler the pull and its
products stay short. -/
structure IsShape (s : shape.Shape) (r : Row) (S : Shaped) : Prop where
  holds : s.scale.val = S.D ∧ s.rest.length = 11 ∧ (∀ j : Fin 11, IntsAre (s.rest.val[j.val]!).val (S.x j)) ∧
    IntsAre s.inverse.val (Relation.whole S.inv) ∧ IntsAre s.phi.val (Relation.whole S.phi)
  small : Scale S.D ∧ Ranged S.D S.x ∧ ∀ t, |S.inv t| ≤ 2 ^ 116 ∧ |S.phi t| ≤ 2 ^ 116
  short : ∀ g n, ∑ t : Fin 257, g t ^ 2 < 2 ^ 170 → InRange r n → ∀ t,
    |pulled r S g n t| < 2 ^ 100 ∧ ∀ j, |spin (S.x j) (pulled r S g n) t| ≤ 2 ^ 107 * S.D

/-- On any rest of eleven polynomials, shape gives kappa with its inverse and phi in the ranges that a nonce needs, or the test that fails. -/
def Shapes : Prop := Words64 → ∀ d r, OnRow d r → ∀ (D : I64) x, Scale D.val →
  ∀ rest : Slice (Std.Array I64 256#usize), rest.length = 11 → (∀ j : Fin 11, IntsAre (rest.val[j.val]!).val (x j)) →
    shape.shape d rest D ⦃ y => match y, checked r D.val x with
      | .Ok s, .ok κ => IntsAre s.kappa.val (Relation.whole κ) ∧ IsShape s r (shapeOf r D.val x κ)
      | .Err e, .error e' => e = e'
      | _, _ => False ⦄

/-- A rest that passes gives the model's kappa, which leaves room for the pad at each admissible challenge. -/
def Roomy : Prop := ∀ r ∈ rows, ∀ D x κ, Scale D → checked r D x = .ok κ → Squares.shape r x D = some κ ∧
  ∀ c, JointTest.Fit c → ∑ k, spin c (Relation.whole κ) k ^ 2 ≤ (r.Bt : ℤ) ^ 2

def KeyCheck : Prop := Shapes ∧ Roomy

end Refine.PingoHelped
