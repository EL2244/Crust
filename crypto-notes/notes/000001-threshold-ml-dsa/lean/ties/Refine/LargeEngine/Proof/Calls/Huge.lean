import Refine.LargeEngine.Proof.Calls.Laws
import Refine.LargeEngine.Proof.Huge
/-! The claims modulo 2^128 as steps. -/
noncomputable section
namespace Refine.LargeEngine.Calls
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
open Proof
variable [W : Fact Words64]
@[step] theorem huge.big_spec (a : Element) (y : Pt .Huge) (h : IsElem .Huge a y) : huge.big a ⦃ r => IsBig r y ⦄ :=
  (onHuge_holds W.out).1 a y h
@[step] theorem huge.mul_spec (a b : Array U128 8#usize) (x y : Pt .Huge) (ha : IsBig a x) (hb : IsBig b y) :
    huge.mul a b ⦃ r => IsBig r (x * y) ⦄ := (onHuge_holds W.out).2.1 a b x y ha hb
@[step] theorem huge.lagrange_spec (nodes targets : Slice Element) (x y : List (Pt .Huge)) (hx : AreElems .Huge nodes.val x)
    (hy : AreElems .Huge targets.val y) (h : x.length ≤ 512) (h' : y.length ≤ 512) :
    huge.lagrange nodes targets ⦃ r => List.Forall₂ IsBig r.val (weightTable x y) ⦄ := (onHuge_holds W.out).2.2.1 nodes targets x y hx hy h h'
/-- The rows are the length over the columns. -/
@[step] theorem huge.matrix_spec (a : Slice U128) (cols : Usize) (h : a.val.length = a.val.length / cols.val * cols.val)
    (hr : a.val.length / cols.val < 2 ^ 16) (hc : cols.val < 2 ^ 16) : huge.matrix a cols ⦃ r =>
      IsMat .Huge r (matOf (nats a.val) (a.val.length / cols.val) cols.val) ∧
      IsMat .Wide r (matOf (nats a.val) (a.val.length / cols.val) cols.val) ⦄ := by
  have := (onHuge_holds W.out).2.2.2.1 a cols _ h hr hc
  rwa [show (if cols.val = 0 then 0 else a.val.length / cols.val) = a.val.length / cols.val by split <;> [simp [‹cols.val = 0›]; rfl]] at this
@[step] theorem huge.expand_spec (a : Slice (Array U128 8#usize)) (cols : Usize) (y : List (Pt .Huge)) (hy : List.Forall₂ IsBig a.val y)
    (h : 1 ≤ cols.val) (h' : cols.val ≤ 512) (hd : cols.val ∣ y.length) (hr : y.length / cols.val ≤ 4096) :
    huge.expand a cols ⦃ r => IsMat .Huge r (expand .Huge y cols.val) ⦄ := (onHuge_holds W.out).2.2.2.2.1 a cols y hy h h' hd hr
@[step] theorem huge.invert_spec (a : Slice U128) (n : Usize) (h : n.val < 2 ^ 16) (hl : a.val.length = n.val * n.val) :
    huge.invert a n ⦃ r => r.val.length = n.val * n.val ∧ (IsUnit ((matOf (nats a.val) n.val n.val).modulo (2 ^ 128)) →
      ∀ i < n.val, ∀ k < n.val, (matOf (nats r.val) n.val n.val).val i k = ((matOf (nats a.val) n.val n.val).inverse (2 ^ 128)).val i k) ⦄ :=
  (onHuge_holds W.out).2.2.2.2.2.1 a n h hl
@[step] theorem huge.duals_spec : huge.duals ⦃ r => IsMat .Huge r duals ∧ IsMat .Wide r duals ⦄ := (onHuge_holds W.out).2.2.2.2.2.2

end Refine.LargeEngine.Calls
