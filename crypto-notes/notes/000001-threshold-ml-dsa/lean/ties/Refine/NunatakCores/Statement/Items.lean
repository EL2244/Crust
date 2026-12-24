import Refine.SeedEngine.Statement.Name
import Refine.NunatakCores.Statement.Profile
import Rust.NunatakCores.Funs.Items
/-! # The body of a request

Section 3 of specs/nunatak-cores.md. An item is named by the last digest of its batch and its index there, and an attempt by the
same digest and its number. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine (Abort)
open Common (Bytes)

/-- The last digest of a batch, and a number. -/
abbrev Ident := Bytes × ℕ
def nameId (n : items.Name) : Ident := (bytes n.batch.val, n.index.val)
/-- The parts of each attempt, with none for a new item. -/
def named (o : items.Order) : List (List (Option Ident)) := o.attempts.val.map fun a => a.val.map (·.map nameId)
/-- The carried items, in the order of the request. -/
def carried (o : items.Order) : List Ident := (named o).flatten.reduceOption
/-- The same, each with its part. -/
def carriedAt (o : items.Order) : List (Ident × ℕ) := (named o).flatMap fun a => a.zipIdx.filterMap fun x => x.1.map (·, x.2)
/-- Each value once, in the order in which the values first occur. -/
def firsts {α : Type} (l : List α) : List α := l.foldl (fun out x => if x ∈ out then out else out ++ [x]) []
/-- The listed batches. -/
def batchesOf (o : items.Order) : List Bytes := firsts ((carried o).map (·.1))
/-- The three bytes of a part. -/
def partBytes (batches : List Bytes) : Option Ident → Bytes
  | none => [0, 0, 0]
  | some x => le 1 (batches.idxOf x.1 + 1) ++ le 2 x.2
/-- The body of a request. -/
def body (o : items.Order) : Bytes :=
  le 4 o.signers.val ++ le 1 (named o).length ++ le 1 (batchesOf o).length ++ (batchesOf o).flatten ++
    (named o).flatten.flatMap (partBytes (batchesOf o)) ++ if o.approvers.val = 0 then [] else le 4 o.approvers.val

/-- The orders that the reader of a body accepts. A party's tests on signers, preparers and carried items follow. -/
structure Ordered (p : profile.Profile) (o : items.Order) : Prop where
  count : 1 ≤ (named o).length ∧ (named o).length ≤ 64
  parts : ∀ a ∈ named o, a.length = 1 + p.stages.val
  index : ∀ x ∈ carried o, x.2 < 64 * (1 + p.stages.val)
  once : (carried o).Nodup
  few : (batchesOf o).length ≤ 255
  approvers : Approve p o.signers.val o.approvers.val
/-- The count of attempts is in range, the length fits both counts, and the set of approvers is not admitted. -/
def Foreign (p : profile.Profile) (b : Bytes) : Prop :=
  let count := (b.getD 4 0).val
  let last := 6 + 64 * (b.getD 5 0).val + 3 * count * (1 + p.stages.val)
  1 ≤ count ∧ count ≤ 64 ∧ b.length = last + (if p.approvers.val = 0 then 0 else 4) ∧
    ¬ Approve p (number (b.take 4)) (number (b.drop last))
/-- The one accepted order with this body, or the refusal. -/
def orderOf (p : profile.Profile) (b : Bytes) : Except Abort items.Order :=
  if h : ∃ o, Ordered p o ∧ body o = b then .ok h.choose else .error (if Foreign p b then .Order else .Malformed)

/-- **Orders.** batches and encode give the listed batches and the body. decode returns on all bytes, with the one accepted order that
has them as its body, or the refusal. held joins the names of the listed batches and the roundings of the carried nonces. -/
def Orders : Prop := Words64 →
  (∀ o : items.Order, (named o).length < 2 ^ 16 → (∀ a ∈ named o, a.length < 2 ^ 16) →
    items.Order.batches o ⦃ r => r.val.map (bytes ·.val) = batchesOf o ⦄ ∧
    ((batchesOf o).length ≤ 255 → items.Order.encode o ⦃ r => bytes r.val = body o ⦄)) ∧
  (∀ p : profile.Profile, p.stages.val ≤ 6 → p.n.val ≤ 31 →
    (∀ o o', Ordered p o → Ordered p o' → body o = body o' → o = o') ∧
    ∀ b : Slice U8, items.Order.decode p b ⦃ r => Matches Eq r (orderOf p (bytes b.val)) ⦄) ∧
  ∀ (rids : Slice (Array U8 64#usize)) (g : Slice (alloc.vec.Vec U8)), rids.val.length < 2 ^ 16 → g.val.length < 2 ^ 16 →
    (∀ y ∈ g.val, y.val.length < 2 ^ 16 ∧ ∀ x ∈ y.val, x.val < 8) →
    items.held rids g ⦃ r => bytes r.val = (rids.val.flatMap (bytes ·.val)) ++ g.val.flatMap fun y => pack 3 (nats y.val) ⦄

end Refine.NunatakCores
