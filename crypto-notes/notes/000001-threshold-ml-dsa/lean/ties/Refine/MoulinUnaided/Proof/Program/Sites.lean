import Refine.MoulinUnaided.Proof.Program.Meaning
import Refine.MoulinUnaided.Proof.Mac
/-! # Where stacks, rows and the other values of a session lie -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)

deriving instance Inhabited for mac.Stacks, mac.Placed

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
/-- The sets of rows of a session, in the order of their numbers. -/
def setsOf : List (ℕ × ℕ × (ℕ → RowId)) :=
  let tie : ℕ × ℕ × (ℕ → RowId) := (7, 1283, fun r => .tie (.ofNat _ r))
  let seed : ℕ × ℕ × (ℕ → RowId) := (4, 3, fun r => .omega (.ofNat _ r))
  let key : ℕ × ℕ × (ℕ → RowId) := (982, 9, fun r => .key (.ofNat _ r))
  let tag : ℕ × ℕ × (ℕ → RowId) := (1, 2946, fun _ => .tag)
  match k with
  | .keygen => [tie, seed, (1, 2, fun _ => .bits), (512, 8, fun r => .tz (.ofNat _ (r / 2), .ofNat _ r)), tag]
  | .reshare => [tie, seed, key, tag]
  | .batch nb => key :: ((List.range (4 * nb)).flatMap fun a =>
      [(1, 3201, fun _ => .gate (tn a)), (1, 120, fun _ => .cell (tn a)), (256, 3, fun r => .digit (tn a) (.ofNat _ r))]) ++
      tag :: (List.range (4 * nb)).map fun a => (429, 1, fun r => .cover (tn a) (.ofNat _ r))
/-- The first values of the regions of twins and of free values. -/
def twinStarts : List ℕ := match k with
  | .keygen => [0, 1408] | .reshare => [] | .batch nb => (List.range (2 * nb)).map (11264 * ·)
def freeStarts : List ℕ := match k with
  | .keygen => [0, 0, 30720, 30984] | .reshare => []
  | .batch nb => (List.range nb).map (21 * 11264 * ·) ++
      (List.range (4 * nb)).flatMap fun a => [21 * 11264 * nb + 1929 * a, 21 * 11264 * nb + 1929 * a + 764]
structure PlacementIs (pl : placement.Placement) : Prop where
  layout : LayoutIs pl.layout k.cts k.pairs (shownOf k)
  laid : LaidOut k pl.layout
  sets : List.Forall₂ (fun S x => Sited k S x.1 x.2.1 x.2.2 ∧ ∀ a ∈ S.carried.val, a.val = U32.max) pl.sets.val (setsOf k)
  copies : pl.copies.val = k.copies
  met : nats pl.met.val = (List.range (if k.blocks = 0 then 0 else 16384 * 3)).map fun a => (copyAt k a).elim U32.max (·.2.val)
  numbers : pl.copy_numbers.val.length = pl.met.val.length ∧ ∀ a < pl.met.val.length, (copyAt k a).isSome →
    pl.copy_numbers.val[a]!.val = ((List.range a).filterMap (copyAt k)).length
  twins : pl.twins.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) =
    (List.range (k.blind + 11264 * k.blocks)).map fun t => (k.twinAt t 0, k.twinAt t 1)
  plain : nats pl.plain.val = (List.range k.plains).map (Nat.nth k.Empty)
  free : nats pl.free.val = (List.range k.needs).map (Nat.nth k.Free)
  twin_starts : nats pl.twin_starts.val = twinStarts k
  free_starts : nats pl.free_starts.val = freeStarts k

variable (V : View) (R : Run)
/-- The place among all opened values at which the label l of ls opened. -/
def spotOf (ls : List Lab) (l : Lab) : ℕ := (shownOf V.k).length + ls.idxOf l
/-- The set notes where the ties of its masks and the links of its keys opened, for those among ls. -/
structure Carried (S : mac.Placed) (n w : ℕ) (ρ : ℕ → RowId) (ls : List Lab) : Prop extends Sited V.k S n w ρ where
  tie : ∀ r < n, ∀ i < w, let l := Lab.tie (maskAt (ρ r) i)
    S.carried.val[r * w + i]!.val = if l ∈ ls then spotOf V ls l else U32.max
  link : ∀ r < n, ∀ u < span V.k w, 0 < u → ∀ j : Fin 3, let l := Lab.tie (.key (ρ r) (.ofNat _ u) j)
    l ∈ ls → S.links.val[span V.k w * r + u]!.val + j = spotOf V ls l
/-- The same for all sets of the session. -/
def AllCarried (sets : List mac.Placed) (ls : List Lab) : Prop :=
  List.Forall₂ (fun S x => Carried V S x.1 x.2.1 x.2.2 ls) sets (setsOf V.k)
/-- No label of ms is a tie to a mask or a key of a row. -/
def NoRows (ms : List Lab) : Prop := (∀ r i, Lab.tie (.mask r i) ∉ ms) ∧ ∀ r u l, Lab.tie (.key r u l) ∉ ms
/-- The rows ρ as the run keeps them. -/
def rowsAt (n w : ℕ) (ρ : ℕ → RowId) : RowsOf n w where
  key r := coords.symm fun l => ev V.k (alpha (ρ r) l) R.σ
  mask r i := ev V.k (MoulinUnaided.Layout.cell (maskAt (ρ r) i)) R.σ
  tie r i := V.tie (maskAt (ρ r) i)
  mac r i := coords.symm fun l => ev V.k (V.rowProd (ρ r) l (.ofNat _ i)) R.σ
end Refine.MoulinUnaided.Prog
