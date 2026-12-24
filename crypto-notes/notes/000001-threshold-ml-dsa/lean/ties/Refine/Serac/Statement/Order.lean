import Refine.Serac.Statement.Profile
import Refine.NunatakCores.Statement.Items
import Rust.Serac.Funs.Order
/-! # The body of a request

Section 5 of specs/serac.md. An item is named by the last digest of its batch and its index there. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Ident firsts partBytes)
open seed_engine (Abort)
open Common (Bytes)

def nameId (n : order.Name) : Ident := (bytes n.batch.val, n.index.val)
/-- The parts of each attempt, with none for new blocks. -/
def partsOf (all : List (alloc.vec.Vec (Option order.Name))) : List (List (Option Ident)) := all.map fun a => a.val.map (·.map nameId)
def named (o : order.Order) : List (List (Option Ident)) := match o.task with | .Attempts _ all => partsOf all.val | _ => []
/-- The named items, in the order of the request, and the listed batches. -/
def carried (o : order.Order) : List Ident := (named o).flatten.reduceOption
def batchesOf (o : order.Order) : List Bytes := firsts ((carried o).map (·.1))
/-- The kind, and the count of attempts, nonces or kits. -/
def kindOf : order.Task → ℕ | .Attempts .. => 0 | .Nonces .. => 1 | .Kits _ => 2
def countOf : order.Task → ℕ | .Attempts _ all => all.val.length | .Nonces n _ => n.val | .Kits n => n.val
/-- The body of a request. -/
def body (o : order.Order) : Bytes := le 1 (kindOf o.task) ++ le 4 o.signers.val ++ le 2 (countOf o.task) ++ match o.task with
  | .Attempts τ _ => le 1 τ.val ++ le 1 (batchesOf o).length ++ (batchesOf o).flatten ++ (named o).flatten.flatMap (partBytes (batchesOf o))
  | .Nonces _ pool => pool.elim [] (bytes ·.val)
  | .Kits _ => []

/-- The forms that a party accepts. Its tests on sets, turns and pools follow. -/
structure Ordered (p : profile.Profile) (o : order.Order) : Prop where
  count : 1 ≤ countOf o.task ∧ countOf o.task ≤ [128, 128, 1024][kindOf o.task]!
  turn : ∀ τ all, o.task = .Attempts τ all → τ.val < 256
  parts : ∀ a ∈ named o, a.length = 1 + stages p ∧ a[0]! ≠ none
  index : ∀ x ∈ carried o, x.2 < 2 ^ 16
  once : (carried o).Nodup
  few : (batchesOf o).length ≤ 255
/-- The one accepted order with this body, or the refusal. -/
def orderOf (p : profile.Profile) (b : Bytes) : Except Abort order.Order :=
  if h : ∃ o, Ordered p o ∧ body o = b then .ok h.choose else .error .Malformed

/-- **Orders.** encode gives the body. decode returns on all bytes, with the one accepted order that has them as its body, or the refusal. -/
def Orders : Prop := Words64 →
  (∀ o : order.Order, (named o).length < 2 ^ 16 → (∀ a ∈ named o, a.length < 2 ^ 16) → (batchesOf o).length ≤ 255 →
    order.Order.encode o ⦃ r => bytes r.val = body o ⦄) ∧
  ∀ p : profile.Profile, stages p ≤ 3 → (∀ o o', Ordered p o → Ordered p o' → body o = body o' → o = o') ∧
    ∀ b : Slice U8, order.Order.decode p b ⦃ r => Matches Eq r (orderOf p (bytes b.val)) ⦄

end Refine.Serac
