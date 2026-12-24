import Refine.MoulinMajorityFull.Proof.PackedShapeIs
import Refine.MoulinMajorityFull.Proof.PackedShapeTurn
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Finset

def openD (ss : List ℕ) (dg D s : ℕ) : List ℕ := if s ∈ ss then
  (List.range D).filter (fun g => decide (turnPlace ss.length (ss.idxOf s) g < ss.length - dg - 1)) else []
def othersN (ss : List ℕ) (d : ℕ) : List ℕ := ss.filter (· ≠ d)
def fixingN (ss : List ℕ) (dg d g : ℕ) : List ℕ := (othersN ss d).filter (· ∉ toldN ss dg d g)
def lagZ {m : ℕ} (pts : List ℕ) (v : ℕ → ZMod m) (x : ZMod m) : ZMod m :=
  ∑ k ∈ range pts.length, v k * ∏ k' ∈ (range pts.length).erase k,
    (x - (pts.getD k' 0 : ZMod m)) * ((pts.getD k 0 : ZMod m) - pts.getD k' 0)⁻¹
def polyZ {m : ℕ} (ss : List ℕ) (dg d : ℕ) (z : ℕ → ℕ → ZMod m) (g : ℕ) (x : ZMod m) : ZMod m :=
  lagZ (fixingN ss dg d g) (fun k => z ((othersN ss d).idxOf ((fixingN ss dg d g).getD k 0)) g) x
def entriesZ {m : ℕ} (ss : List ℕ) (dg d D : ℕ) (z : ℕ → ℕ → ZMod m) : List (ZMod m) :=
  ss.flatMap fun j => ((List.range D).filter (fun g => decide (j ∈ toldN ss dg d g))).map fun g =>
    polyZ ss dg d z g j - z ((othersN ss d).idxOf j) g

structure Fits (ds ss : List ℕ) (wd ct : ℕ) : Prop where
  (ds_nodup : ds.Nodup) (ss_nodup : ss.Nodup) (ss_sub : ∀ x ∈ ss, x ∈ ds)
  (small : ds.length ≤ 128 ∧ wd ≤ 128 ∧ ct ≤ 2 ^ 26 ∧ ∀ x ∈ ds, x < 256)
def Distinct (m : ℕ) (ds : List ℕ) : Prop := ((0 :: ds).map (fun x : ℕ => (x : ZMod m))).Nodup

end Refine.MoulinMajorityFull.Packed
