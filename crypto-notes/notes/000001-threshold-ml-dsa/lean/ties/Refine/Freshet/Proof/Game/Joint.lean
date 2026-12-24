import Refine.Freshet.Statement.Game
import Common.Tools.Coupled
import Common.Tools.Calls
import Common.Tools.Same
import Common.Tools.OracleTable
import Common.OracleGames.Main
/-! # The run of the reduction in the model's game -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
open scoped ENNReal
variable [Lock] {Y : Setting}

abbrev Pairs (Y : Setting) := Party Y → Bytes × Y.K.SK
/-- The model's steps and the signers, under the reduction. -/
def under (a : Rho × Mat) (k : Pairs Y) : (c : Views.Move Y.St ⊕ Party Y × Bytes) → Views.State Y.St →
    Views.O Y.St (Two Views.Move.Reply (fun _ => Option Bytes) c × Views.State Y.St)
  | .inl y, m => Views.step Y.St a y m
  | .inr (i, b), m => (·, m) <$> onH (Y.K.sign (k i).2 b)
/-- The end of a run. -/
structure End (Y : Setting) where (a : Rho × Mat) (k : Pairs Y) (o : Output) (t : Notes Y) (m : Views.State Y.St)
def played (base : Oracles) (A : Adversary Y) : Views.O Y.St (End Y) := do
  let a ← sample (unif (Rho × Mat))
  let k ← each Y.s.n fun _ => onH Y.K.keygen
  let r ← (run base a (fun i => (k i).1) A).serve (under a k) .empty
  pure ⟨a, k, r.1.1, r.1.2, r.2⟩
def forgeryOf (Y : Setting) (o : Output) : Views.Forgery :=
  ⟨Y.view (bytes o.M.val) / Y.S.cap, bytes o.M.val, fix 48 (bytes o.fin.val), sigOf ((bytes o.fin.val).drop 48)⟩
/-- The verdict of the model's game. -/
def judged (final : Bool) (e : End Y) : Views.O Y.St Prop := do
  let ok ← Views.valid e.a e.m (forgeryOf Y e.o)
  pure (ok ∧ few final e.m (bytes e.o.M.val))
/-- An identity key begins with the seed of the matrix. -/
def End.Seeded (e : End Y) : Prop := ∃ i, fix 32 (e.k i).1 = e.a.1
/-- The mean over whole tables of the chance that p gives a true proposition. -/
def whole (p : Views.O Y.St Prop) : ℝ≥0∞ :=
  letI : ∀ z : Views.Point Y.St, MeasurableSpace z.Ans := fun _ => ⊤
  ∫⁻ g, Common.fixed g p True ∂Measure.infinitePi fun z => (Views.Point.law z).toMeasure
theorem whole_eq_lazy (p : Views.O Y.St Prop) : whole p = lazy Views.Point.law p (fun _ => none) True := by
  let _ : ∀ z : Views.Point Y.St, MeasurableSpace z.Ans := fun _ => ⊤
  have : ∀ z : Views.Point Y.St, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z : Views.Point Y.St, Countable z.Ans := fun z => by
    rcases z with _ | x
    · infer_instance
    · cases x <;> infer_instance
  have one (p : PMF Prop) : ∑' a, p a * (if a then 1 else 0) = p True := by
    rw [tsum_eq_single True fun b hb => by simp [show ¬ b from fun h => hb (eq_true h)]]; simp
  simp only [whole, ← one]
  exact (drawn _ _ _ _ p _).symm

end Refine.Freshet.Code
