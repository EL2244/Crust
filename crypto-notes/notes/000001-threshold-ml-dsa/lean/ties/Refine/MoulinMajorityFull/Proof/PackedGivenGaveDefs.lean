import Refine.MoulinMajorityFull.Proof.MixerPal
import Refine.MoulinMajorityFull.Proof.PackedShapeLayout
import Refine.MoulinMajorityFull.Proof.PackedShapeRoots
open Moulin
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std moulin_majority_full MoulinMajority Refine.MoulinMajorityFull

def lensOf (shows : List Reveal) : List ℕ := shows.map (·.covers.val.length)
def startOf (shows : List Reveal) (i : ℕ) : ℕ := ((lensOf shows).take i).sum
def heldOf (k : ℕ) (sh : Reveal) (a : ℕ) (R T : List Fp) : List Fp :=
  (List.range sh.covers.val.length).flatMap fun v => (List.range k).map fun s =>
    R.getD (k * (a + v) + s) 0 + T.getD (k * (sh.covers.val.map (·.val)).getD v 0 + s) 0
def heldAll (k : ℕ) (shows : List Reveal) (R T : List Fp) : List (List Fp) :=
  (List.range shows.length).map fun i => (shows[i]?).elim [] fun sh => heldOf k sh (startOf shows i) R T
def mixUnitsL (k : ℕ) (x : List Fp) : List Fp := let c := Check.ceilDiv 256 k
  (List.range x.length).map fun y => let U := y / (c * k); let q := y % (c * k); let p := c * (q % k) + q / k
    if p < 256 then Packed.mix (fun v => x.getD (unitPlace k (c * k * U + v)) 0) p else x.getD y 0
def contrib (k : ℕ) (kind : Kind) (x : List Fp) : List Fp × List Fp × List Fp :=
  match kind with
  | .Square => (x.map rootOr ++ x.map invRootOr, [], [])
  | .Mixed => (mixUnitsL k x, [], [])
  | .Masked => (x, [], [])
  | .Nx => ([], x, [])
  | .Tie | .Good => ([], [], x)
def sidesL (k : ℕ) (shows : List Reveal) (xs : List (List Fp)) : List Fp × List Fp × List Fp :=
  ((shows.zip xs).map fun p => contrib k p.1.kind p.2).foldl (fun a b => (a.1 ++ b.1, a.2.1 ++ b.2.1, a.2.2 ++ b.2.2)) ([], [], [])
def rootedL (shows : List Reveal) (xs : List (List Fp)) : Prop :=
  ∀ p ∈ shows.zip xs, p.1.kind = .Square → firstBad p.2 = none

end Refine.MoulinMajorityFull.Packed
