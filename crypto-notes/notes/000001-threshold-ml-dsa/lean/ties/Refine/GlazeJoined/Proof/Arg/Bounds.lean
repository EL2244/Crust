import Refine.GlazeJoined.Proof.Sizes
import Refine.GlazeProof.Proof.PcsRows
/-! # Bounds on the sizes of an argument -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (nats_at)

/-- Numbers that all four sets of sizes meet. -/
structure Bounds (S : Sizes) : Prop where
  (hash : 48 ≤ S.hash ∧ S.hash ≤ 64) (rows : 49 ≤ S.rows ∧ S.rows ≤ 76) (layers : 2 ≤ S.layers ∧ S.layers ≤ 3) (points : 5 ≤ S.points ∧ S.points ≤ 6)
  (mixes : 5 ≤ S.mixes ∧ S.mixes ≤ 6) (positions : 21 ≤ S.positions ∧ S.positions ≤ 26) (tests : S.tests ≤ 19) (wide : S.wide = 4)
  (layer : S.layer = 17 + S.points) (degree : S.degree = 48 + 2 * S.points) (down : S.down = 19 - S.points)
  (columns : S.columns = 1 + S.rows + 4 * S.mixes) (across : S.across ≤ 37 ∧ S.columns ≤ S.layers * S.across) (lines : S.lines ≤ 69)
  (span : S.span = S.across + S.positions)
theorem Fine.bounds {S} (f : Fine S) : Bounds S := by rcases f with rfl | rfl | rfl | rfl <;> constructor <;> decide
theorem Fine.first {S} (f : Fine S) (k : ℕ) : S.first k = 1 + S.rows + 4 * k := by rw [Sizes.first, f.bounds.wide]

/-- Degree, columns and first column of polynomial j. -/
def degAt (S : Sizes) (j : ℕ) : ℕ := if j < S.rows + 1 then S.layer - 1 else S.degree
def colAt (S : Sizes) (j : ℕ) : ℕ := if j < S.rows + 1 then 1 else 4
def firstAt (S : Sizes) (j : ℕ) : ℕ := if j < S.rows + 1 then j else 1 + S.rows + 4 * (j - (S.rows + 1))
theorem two_parts (a b x y : ℕ) : List.replicate a x ++ List.replicate b y = (List.range (a + b)).map fun j => if j < a then x else y := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_append, List.getElem_replicate, List.length_replicate, List.getElem_map, List.getElem_range]
  split_ifs <;> rfl
theorem firsts_eq {S} (f : Fine S) : List.range (S.rows + 1) ++ (List.range S.mixes).map S.first = (List.range (S.rows + 1 + S.mixes)).map (firstAt S) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_append, List.length_range, List.getElem_map, List.getElem_range, firstAt, f.first]
  split_ifs <;> rfl
theorem ShapeIs.at {sh S} (h : ShapeIs sh S) (f : Fine S) : nats sh.degs.val = (List.range (S.rows + 1 + S.mixes)).map (degAt S) ∧
    nats sh.cols.val = (List.range (S.rows + 1 + S.mixes)).map (colAt S) ∧ nats sh.first.val = (List.range (S.rows + 1 + S.mixes)).map (firstAt S) :=
  ⟨h.degs.trans (two_parts ..), by rw [h.cols, f.bounds.wide]; exact two_parts .., h.first.trans (firsts_eq f)⟩

end Refine.GlazeJoined
