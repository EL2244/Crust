import Refine.MoulinUnaided.Proof.Program.Sites
import Refine.MoulinBlock.Proof.Program.Places
/-! # Where stacks, rows and the other values of a block lie -/
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout

variable (k : Kind)
structure StacksAre (S : mac.Stacks) : Prop where
  first : nats S.first.val = (List.range k.stacks).map k.first
  masks : nats S.masks.val = (List.range k.stacks).map k.width
/-- The places that a row of w masks takes. -/
def span (w : ℕ) : ℕ := (w + k.c - 1) / k.c
/-- The set holds the n rows ρ, of w masks each, at their places. -/
structure Sited (S : mac.Placed) (n w : ℕ) (ρ : ℕ → RowId) : Prop where
  stacked : StacksAre k S.stacks
  rows : S.rows.val = n
  masks : S.masks.val = w
  uses : ∀ r < n, (ρ r).Uses k ∧ (ρ r).size = w
  apart : ∀ r < n, ∀ r' < n, ρ r = ρ r' → r = r'
  starts : nats S.starts.val = (List.range (n + 1)).map fun r => span k w * r
  places : nats S.places.val = (List.range (n * span k w)).map fun i => k.rowAt (ρ (i / span k w)) (i % span k w)
  links : S.links.val.length = n * span k w
  carried : S.carried.val.length = n * w
/-- The sets of rows of a block, in the order of their numbers. -/
def setsOf : List (ℕ × ℕ × (ℕ → RowId)) :=
  (982, 9, fun r => .key (.ofNat _ r)) :: ((List.range 238).flatMap fun a =>
    [(1, 3201, fun _ => .gate (tn a)), (1, 120, fun _ => .cell (tn a)), (256, 3, fun r => .digit (tn a) (.ofNat _ r))]) ++
    (1, 2946, fun _ => .tag) :: (List.range 238).map fun a => (429, 1, fun r => .cover (tn a) (.ofNat _ r))
structure PlacementIs (pl : placement.Placement) : Prop where
  layout : LayoutIs pl.layout k.cts k.pairs (shownOf k)
  laid : LaidOut k pl.layout
  profile : pl.profile = moulin_lines.profile.D18
  group : pl.group.val = 6
  sets : List.Forall₂ (fun S x => Sited k S x.1 x.2.1 x.2.2 ∧ ∀ a ∈ S.carried.val, a.val = U32.max) pl.sets.val setsOf
  copies : pl.copies.val = k.copies
  met : nats pl.met.val = (List.range (16384 * 12)).map fun a => (copyAt k a).elim U32.max (·.2.2.val)
  numbers : pl.copy_numbers.val.length = pl.met.val.length ∧ ∀ a < pl.met.val.length, (copyAt k a).isSome →
    pl.copy_numbers.val[a]!.val = ((List.range a).filterMap (copyAt k)).length
  twins : pl.twins.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) =
    (List.range (k.blind + 2816 * k.tries)).map fun t => (k.twinAt t 0, k.twinAt t 1)
  plain : nats pl.plain.val = (List.range k.plains).map (Nat.nth k.Empty)
  free : nats pl.free.val = (List.range k.needs).map (Nat.nth k.Free)
end Refine.MoulinBlock.Prog
