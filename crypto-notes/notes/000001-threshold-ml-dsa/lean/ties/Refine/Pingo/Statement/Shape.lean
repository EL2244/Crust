import Refine.Pingo.Statement.Draws
import Pingo.Ramp.Statement.Table
import Rust.PingoKeys.Funs
/-! # The key check

shape computes the model's program Shape, with the narrower tests of the specification, and the inverse and phi of the model's Nonce. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Squares (shaped Spread energy)
open Coin (Row)

/-- The scale of shares and rests. -/
def scaleOf (r : Row) : ℤ := 1024 * Ramp.scale r
def Ranged (r : Row) (x : Fin 11 → Fin 256 → ℤ) : Prop := ∀ j t, |x j t| ≤ (if j.val < 5 then 128 else 32) * scaleOf r
/-- kappa, or the test that fails. -/
def checked (r : Row) (x : Fin 11 → Fin 256 → ℤ) : Except glaze.key.KeyCheck (Fin 128 → ℤ) := let κ := shaped r x (scaleOf r)
  if ¬ Ranged r x ∨ ∃ t, 2 ^ 18 < |κ t| then .error .Range else if Spread r κ then .ok κ else .error .Pad
def shapeOf (r : Row) (x : Fin 11 → Fin 256 → ℤ) (κ : Fin 128 → ℤ) : Shaped := ⟨scaleOf r, x, Scores.inv κ, Scores.phi r (scaleOf r) x κ⟩

/-- On any rest of eleven polynomials, shape gives kappa with its inverse and phi in the ranges that Nonce needs, or the test that fails. On the sums of a rest in
range, check_squares passes or fails alike. -/
def Shapes : Prop := Words64 → ∀ d r, OnRow d r → ∀ (D : I64) x, D.val = scaleOf r →
  (∀ rest : Slice (Std.Array I64 256#usize), rest.length = 11 → (∀ j : Fin 11, IntsAre (rest.val[j.val]!).val (x j)) →
    shape.shape d rest D ⦃ y => match y, checked r x with
      | .Ok s, .ok κ => IntsAre s.kappa.val (Relation.whole κ) ∧ IsShape s r (shapeOf r x κ)
      | .Err e, .error e' => e = e'
      | _, _ => False ⦄) ∧
  ∀ s : Std.Array (Std.Array I128 128#usize) 2#usize, Ranged r x →
    (∀ p : Bool, IntsAre (s.val[p.toNat]!).val fun t : Fin 128 => energy x p (t.castLE (by omega))) →
    shape.check_squares d s D ⦃ y => (y = .Ok () ↔ (checked r x).isOk) ⦄

/-- A rest that passes gives the model's kappa, which leaves room for the pad at each admissible challenge. -/
def Roomy : Prop := ∀ r ∈ Coin.rows.take 10, ∀ x κ, checked r x = .ok κ → Squares.shape r x (scaleOf r) = some κ ∧
  ∀ c, JointTest.Fit c → ∑ k, Relation.spin c (Relation.whole κ) k ^ 2 ≤ (r.Bt : ℤ) ^ 2

def KeyCheck : Prop := Shapes ∧ Roomy

end Refine.Pingo
