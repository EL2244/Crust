import Refine.LargeEngine.Proof.Copies
/-! The claims on values that are not yet tested. They are named in a step, since the same calls have other claims. -/
noncomputable section
namespace Refine.LargeEngine.Calls
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
open Proof
theorem Terms.values_small [Fact Words64] (t : Terms) (σ : Ring) (h : t.slots.val < 2 ^ 61) :
    Terms.values t σ ⦃ r => r.val = t.slots.val * lanes σ ⦄ := Proof.values_small t σ h
theorem points.digits_one : points.digits 1#usize ⦃ r => ∀ ρ, IsElem ρ r 1 ⦄ := Proof.digits_one
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ]
include L
theorem Planes.plane_words (x : Planes Self (UScalar ty)) (c : Usize) (hl : x.data.val.length = x.planes.val * wordsFor ρ x.count.val)
    (hc : c.val < x.planes.val) : Planes.plane B x c ⦃ r =>
      r.val = (x.data.val.drop (c.val * wordsFor ρ x.count.val)).take (wordsFor ρ x.count.val) ⦄ := (copies_holds.1 B ρ).1 x c hl hc
theorem Planes.plane_mut_words (x : Planes Self (UScalar ty)) (c : Usize) (hl : x.data.val.length = x.planes.val * wordsFor ρ x.count.val)
    (hc : c.val < x.planes.val) : Planes.plane_mut B x c ⦃ r back =>
      r.val = (x.data.val.drop (c.val * wordsFor ρ x.count.val)).take (wordsFor ρ x.count.val) ∧ ∀ y, (back y).planes = x.planes ∧
        (back y).count = x.count ∧ (back y).data.val = x.data.val.setSlice! (c.val * wordsFor ρ x.count.val) y.val ⦄ :=
  Proof.Planes.plane_mut_words B x c hl hc
theorem Planes.words_count (x : Planes Self (UScalar ty)) : Planes.words B x ⦃ r => r.val = wordsFor ρ x.count.val ⦄ := L.words _
theorem points.map_low (nodes targets : Slice Element) (x y : List (Pt ρ)) (hx : AreElems ρ nodes.val x) (hy : AreElems ρ targets.val y)
    (h : 1 ≤ x.length) (h' : x.length ≤ 512) (h'' : y.length ≤ 512) :
    points.map B nodes targets ⦃ r => IsMat ρ r (interp ρ x y) ∧ (ρ ≠ .Huge → r.high.val = []) ⦄ := Points.map_spec hx hy h h' h''

end Refine.LargeEngine.Calls
