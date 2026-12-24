import Refine.LargeEngine.Proof.Calls.Laws
import Refine.LargeEngine.Proof.Matrices
import Refine.LargeEngine.Proof.Matrices.Plain
/-! The claims on matrices as steps. -/
noncomputable section
namespace Refine.LargeEngine.Calls
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
open Proof
@[step] theorem Matrix.new_spec (rows cols : Usize) (h : rows.val < 2 ^ 16) (h' : cols.val < 2 ^ 16) :
    base.Matrix.new rows cols ⦃ r => (∀ ρ, IsMat ρ r (.zero rows.val cols.val)) ∧ r.high.val = [] ⦄ := matrix_new rows cols h h'
@[step] theorem Matrix.row_spec {ρ : Ring} (m : base.Matrix) (M : Mat) (hm : IsMat ρ m M) (i : Usize) (h : i.val < M.rows) :
    base.Matrix.row m i ⦃ r => r.val = (m.at.val.drop (i.val * M.cols)).take M.cols ⦄ := matrix_row m M hm i h
@[step] theorem Matrix.keep_spec {ρ : Ring} (m : base.Matrix) (M : Mat) (hm : IsMat ρ m M) (rows : Usize) (h : rows.val ≤ M.rows) :
    base.Matrix.keep m rows ⦃ r => IsMat ρ r (M.keep rows.val) ∧ (m.high.val = [] → r.high.val = []) ⦄ := matrix_keep m M hm rows h
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ]
variable (m : base.Matrix) (M : Mat) (hm : IsMat ρ m M)
include L hm
@[step] theorem Matrix.times_spec (x : Planes Self (UScalar ty)) (g : Grid) (hx : Holds ρ x g) (h : g.planes = M.cols) :
    base.Matrix.times B m x ⦃ r => Holds ρ r (M.times g) ⦄ := (((onMatrices_holds B ρ).2 m M hm).2.2.1 x g hx h).1
@[step] theorem Matrix.apply_spec (x y : Planes Self (UScalar ty)) (g h : Grid) (hx : Holds ρ x g) (hy : Holds ρ y h) (hg : g.planes = M.cols)
    (hp : h.planes = M.rows) (hc : h.count = g.count) : base.Matrix.apply B m x y ⦃ r => Holds ρ r (M.apply g h) ⦄ :=
  (((onMatrices_holds B ρ).2 m M hm).2.2.1 x g hx hg).2 y h hy hp hc
@[step] theorem Matrix.inverse_spec (h : ρ ≠ .Huge) (e : M.cols = M.rows) : base.Matrix.inverse B m ⦃ r => match r with
    | some r => IsUnit (M.modulo (pub ρ)) ∧ IsMat ρ r (M.inverse (pub ρ)) ∧ r.high.val = []
    | none => ¬ IsUnit (M.modulo (pub ρ)) ⦄ := ((onMatrices_holds B ρ).2 m M hm).2.2.2 h e

end Refine.LargeEngine.Calls
