import Refine.SeedEngineFirm.Statement.Fields
import Refine.SeedEngine.Statement.Link
/-! # The given wires of the link as sums

The sums of kind 3 in section 5 of specs/exact-robust.md on a wire of the link, from public values alone. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
namespace Trace
open _root_.SeedEngine (Stage parts)
variable (P : Plan) (y : Linked) (g : Bytes) (χ : ℕ → Expo) (x : Mem) (d : Dealer)

/-- Lanes of wires with their factors, and a constant. -/
abbrev Spread := List (ℕ × List K) × K
/-- The factors and the constant of an affine function on lists of n elements. -/
def affine (n : ℕ) (φ : List K → K) : List K × K :=
  ((List.range n).map fun i => φ ((List.replicate n 0).set i 1) - φ (List.replicate n 0), φ (List.replicate n 0))
/-- The state after i parts, on the points v of the list. -/
def stageOn (v : List K) (i : ℕ) : Stage K :=
  Stage.afterAt first (claimOf χ d (noteAt P x)) (pair v) (linkCoin g d.owner.val (pair (replyAt P x d.list.val).ks)) i
/-- The claim after i parts, as a sum on the list. -/
def claimAt (i : ℕ) : List K × K := affine (d.depth.val * (d.depth.val + 1)) fun v => (stageOn P g χ x d v i).c
/-- The weight of each run of leaves. -/
def weights : List ℕ := ((nats d.numbers.val).flatMap fun l => (numbersAt P l).bits.val.map (·.2.val)) ++ d.sums.val.flatMap fun _ => [1, 1]
/-- The part of the last row in slot s: the vectors of leaves in this slot with a weight other than 0, in order, and in slot 0 then the list. -/
def last (s : ℕ) : Spread :=
  let all := runs P y χ d
  let u := (stageOn P g χ x d [] (parts d.depth.val)).u
  let start (r : ℕ) := ((all.take r).map fun a => 64 * upto (node P a.1).count.val 64).sum
  let leaves := (all.zipIdx.filter fun r => (node P r.1.1).slot.val = s ∧ (weights P d)[r.2]! ≠ 0).map fun r =>
    (r.1.1, (List.range (node P r.1.1).count.val).map fun a => eqAt u (start r.2 + a) * (gen ^ (r.1.2 a).val + 1))
  let c := claimAt P g χ x d (parts d.depth.val)
  if s = 0 then (leaves ++ [(listWire P d, c.1)], c.2 + 1) else (leaves, 0)
/-- Lane i of wire w, if it is a given wire of the link. -/
def lane (w i : ℕ) : Option Spread := ((dealers P).find? fun d => w ∈ nats [d.left, d.right, d.claims, d.last]).map fun d =>
  if w = d.left.val ∨ w = d.right.val then
    ([(listWire P d, (List.replicate (d.depth.val * (d.depth.val + 1)) 0).set (2 * ending i + if w = d.right.val then 1 else 0) 1)], 0)
  else if w = d.claims.val then let c := claimAt P g χ x d (ending i); ([(listWire P d, c.1)], c.2)
  else last P y g χ x d i

/-- What the calls read: a link with no given factors, and its replies. -/
structure Reads : Prop where
  link : Framed P ∧ LinkOk P ∧ ∀ n ∈ P.numbers.val, ∃ i a, n.factors = .Direct i a
  there : (∀ i < 2, (replyAt P x (coinPlace P i)).There) ∧
    ∀ d ∈ dealers P, (replyAt P x d.list.val).There ∧ ∀ u ∈ d.sums.val, (replyAt P x u.gaps.val).There
/-- The weights and the exponents of a batch, if the streams hold enough good strings. -/
def drawn (rid : Bytes) : Option (Linked × (ℕ → Expo)) := (linkWeigh P rid ⟨[], [], none⟩ x).bind fun y =>
  if ∃ n, 20 * moduli P - 11 ≤ Nat.count (Taken (coinTape P rid x 1)) n then some (y, chi (coinTape P rid x 1)) else none

end Trace

end Refine.SeedEngineFirm
