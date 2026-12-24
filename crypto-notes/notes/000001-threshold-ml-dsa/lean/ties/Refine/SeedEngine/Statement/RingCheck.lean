import Refine.SeedEngine.Statement.Check
import Refine.SeedEngine.Statement.Lam
/-! # The check in the ring over 2^n

Algorithm 4 of specs/seed-engine.md in the check ring of section 1 of specs/serac.md, for any width n and stars of any length.
Blocks, levels, kept values and tested wires are those of Statement.Check. All vectors are read in the check ring. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check.Wide
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives read)
variable (n : ℕ) (P : Plan) (f : Folds)

/-- count elements from place i of a stream on, each from 256 strings of n bits. Section 1 of specs/serac.md fixes this layout. -/
def drawL (t : Tape) (count i : ℕ) : List (Lam n) := (List.range count).map fun a => lamOf n (read t (i + 32 * n * a) (32 * n))
/-- Groups of 256 lanes, the basis and the nodes. The vectors of this ring are read by seen, so the readings of Vec stay empty. -/
def checkL : Checks (Lam n) := ⟨.Z ⟨.ofNat _ n⟩, .L ⟨.ofNat _ n⟩, 256, genL n, nodeL n, fun _ => [], fun _ => [], fun _ => .none,
  fun t count i => some (drawL n t count i, i + 32 * n * count)⟩

/-- Points of wires and public vectors. -/
structure Seen (R : Type) where
  (points publics : ℕ → List R)
/-- What a store holds. Points modulo a power of two are read modulo 2^n. -/
def seen (s : store.Store) : Seen (Lam n) where
  points w := match s.points.val[w]?, (node P w).ring with
    | some (.Wide l), .Z _ => (pointsG (deg P) n (node P w).count.val l.val).map (intoL (deg P) n)
    | some (.L l), _ => l.val.map (elL n)
    | _, _ => []
  publics u := match s.publics.val[u]?, (shown P u).ring with
    | some (.Wide l), .Z _ => l.val.map fun a => (a.val : Lam n)
    | some (.L l), _ => l.val.map (elL n)
    | _, _ => []

/-! ## Rows -/
variable {n}
/-- A line takes one weight for each group. -/
def takes (i : ℕ) : ℕ := upto (line P i).count.val 256
/-- The lines, each with the weights from its first one on. -/
def lines (w : List (Lam n)) : List (Line × List (Lam n)) := (List.range f.small.val.length).map fun k =>
  (line P (nats f.small.val)[k]!, w.drop (((nats f.small.val).take k).map (takes P)).sum)
/-- The width of a ring of values modulo a power of two. -/
def low : Ring → ℕ | .Z k => k | _ => 0
/-- The weight of row i, with the factor of its width. -/
def rowWeight (l : Line × List (Lam n)) (i : ℕ) : Lam n := l.2.getD (i / 256) 0 * 2 ^ (n - low l.1.ring) * genL n ^ (i % 256)
/-- The left factors times weights and the right factors, product by product, with the last group filled. -/
def lefts (x : ℕ → List (Lam n)) (l : Line × List (Lam n)) : List (Lam n) := l.1.form.products.val.flatMap fun p =>
  (List.range (256 * upto l.1.count.val 256)).map fun i => rowWeight l i * (x p.1.val).getD i 0
def rights (x : ℕ → List (Lam n)) (l : Line × List (Lam n)) : List (Lam n) := l.1.form.products.val.flatMap fun p =>
  (List.range (256 * upto l.1.count.val 256)).map fun i => (x p.2.val).getD i 0
/-- A star gives one whole product for each lane b of its second wire. The left factor sums the weights times the lanes that b meets. -/
def starLefts (x : ℕ → List (Lam n)) (l : Line × List (Lam n)) : List (Lam n) := l.1.form.star.toList.flatMap fun a =>
  let p := (x a.2.val).length / 256
  (List.range (x a.2.val).length).map fun b => ∑ i ∈ Finset.range l.1.count.val, rowWeight l i *
    ((if b % 256 + i % 256 < 256 then 1 else -1) * (x a.1.val).getD (256 * (p * (i / 256) + b / 256) + (b % 256 + i % 256) % 256) 0)
def starRights (x : ℕ → List (Lam n)) (l : Line × List (Lam n)) : List (Lam n) := l.1.form.star.toList.flatMap fun a => x a.2.val
/-- The linear part of row i: that of the form, less the wire and the reply. -/
def plain (x : Seen (Lam n)) (L : Line) (i : ℕ) : Lam n := L.form.linear.elim 0 (fun a => (x.points a.val).getD i 0) -
  L.wire.elim 0 (fun a => (x.points a.val).getD i 0) - L.public.elim 0 fun u => (x.publics u.val).getD i 0
/-- The claim of slot s under the weights w, whose groups read the points now. The last mask ends X. -/
def claimIn (x : Seen (Lam n)) (w : List (Lam n)) (s : ℕ) (now : ℕ → List (Lam n)) : Parts (Lam n) :=
  let here := (lines P f w).filter (inSlot s)
  { xs := here.flatMap (lefts now)
    ys := here.flatMap (rights now)
    xw := here.flatMap (starLefts x.points) ++ f.last.toList.map fun a => (x.points a.1.val).getD 0 0
    yw := here.flatMap (starRights x.points) ++ f.last.toList.map fun _ => 0
    z := -(here.map fun l => ∑ i ∈ Finset.range l.1.count.val, rowWeight l i * plain x l.1 i).sum }

/-! ## The steps -/
/-- The claim of slot 0 as a function of the points, and the claims of the further slots. -/
structure Side (R : Type) where
  main : (ℕ → List R) → Parts R
  others : List (Parts R)
namespace Side
/-- The weights of all groups. -/
def weights : ℕ := ((nats f.small.val).map (takes P)).sum
/-- Steps 1 and 2. With no level all rows are read at once. -/
def batch (x : Seen (Lam n)) (t : Tape) (i : ℕ) : Side (Lam n) :=
  let w := drawL n t (weights P f) i
  ⟨fun now => claimIn P f x w 0 (if f.blocks.val = [] then x.points else now),
    (List.range' 1 f.further.val.length).map fun s => claimIn P f x w s x.points⟩
variable (σ : Side (Lam n)) (x : Seen (Lam n))
def values (b : ℕ) : List (Lam n) := (σ.main x.points).values (checkL n) b
/-- Step 4, at a coin z that is no node modulo 2. -/
def fold (b : ℕ) (kept : List (Lam n)) (z : Lam n) : Side (Lam n) := ⟨fun _ => (σ.main x.points).next (checkL n) b false kept z, σ.others⟩
def left : List (Lam n) := [((σ.main x.points).laid (checkL n) 1).X () 0]
/-- Step 5, or the error of each slot if the ring has no level. -/
def tested : List (Lam n) := match f.last with
  | some a => [some (), none].map fun i => ((σ.main x.points).laid (checkL n) 1).tested
      (fun _ => (step P a.2.val).public.elim 0 fun u => (x.publics u.val).getD 0 0) i ()
  | none => (σ.main x.points :: σ.others).map (·.error (checkL n))
end Side

/-! ## Rules on the plan -/
variable (n)
/-- The groups of products. -/
def groups : ℕ := ((nats f.small.val).map fun i => takes P i * (line P i).form.products.val.length).sum
/-- The wires of a line have its count. The first wire of a star has as many lanes for each 256 of the line as the second one has. -/
def LineOk (i : ℕ) : Prop :=
  let L := line P i
  i < P.lines.val.length ∧ (∃ k, L.ring = .Z k ∧ 1 ≤ k.val ∧ k.val ≤ n) ∧ 0 < L.count.val ∧ L.slot.elim 0 (·.val) ≤ f.further.val.length ∧
  (∀ w ∈ formWires L.form, IsWire P w L.ring L.count.val) ∧ (∀ a ∈ L.wire, IsWire P a.val L.ring L.count.val) ∧
  (∀ u ∈ L.public, IsShown P u.val L.ring L.count.val) ∧ ∀ a ∈ L.form.star, ∃ G p, (0 < p ∧ 256 * (p * G) < cap) ∧ L.count.val = 256 * G ∧
    IsWire P a.1.val L.ring (256 * (p * G)) ∧ IsWire P a.2.val L.ring (256 * p)
structure RingOk : Prop where
  ring : (∃ k, f.ring = .L k ∧ k.val = n) ∧ 1 ≤ n ∧ Valid P.terms
  lines : ∀ i ∈ nats f.small.val, LineOk n P f i
  size : ((nats f.small.val).map fun i => (line P i).count.val * ((line P i).form.products.val.length + 1) +
    (line P i).form.star.elim 0 fun a => (node P a.2.val).count.val).sum < cap ∧ f.further.val.length < cap
  blocks : (∀ l < f.blocks.val.length, 1 ≤ blocks f l ∧ blocks f l ≤ 8) ∧ (f.blocks.val ≠ [] → 0 < groups P f → blocks f 0 = 8)
  last : match f.last with
    | none => f.blocks.val = []
    | some a => f.blocks.val ≠ [] ∧ f.further.val = [] ∧ a.2.val < P.steps.val.length ∧ (step P a.2.val).public.isSome

/-! ## What the calls read -/
variable (s : store.Store)
/-- The planes of a wire, the values of a public vector, and whole elements. -/
def HasPoints (w : ℕ) : Prop :=
  ∃ l k, s.points.val[w]? = some (.Wide l) ∧ (node P w).ring = .Z k ∧ l.val.length = deg P * (node P w).count.val
def HasValues (u : ℕ) : Prop :=
  ∃ l k, s.publics.val[u]? = some (.Wide l) ∧ (shown P u).ring = .Z k ∧ l.val.length = (shown P u).count.val
def HasWhole (v : List store.Data) (i : ℕ) : Prop := ∃ l, v[i]? = some (.L l) ∧ l.val ≠ []
/-- A star that was kept at its sending is the star of the points, at the width of the line. -/
def Kept (L : Line) : Prop := ∀ e ∈ s.stars.val, L.form.star = some e.1 → ∃ l, e.2 = .Wide l ∧ l.val.length = deg P * L.count.val ∧
  ∀ x y, s.points.val[e.1.1.val]? = some (.Wide x) → s.points.val[e.1.2.val]? = some (.Wide y) → ∀ i < L.count.val,
    let read (w : Wire) := laneG (deg P) (low L.ring) (node P w.val).count.val
    laneG (deg P) (low L.ring) L.count.val l.val i =
      starAt ((node P e.1.2.val).count.val / 256) (read e.1.1 x.val) (read e.1.2 y.val) (i / 256) (i % 256)
def RowsThere : Prop := (∀ i ∈ nats f.small.val, let L := line P i
  (∀ w ∈ formWires L.form, HasPoints P s w) ∧ (∀ a ∈ L.wire, HasPoints P s a.val) ∧ (∀ u ∈ L.public, HasValues P s u.val) ∧
    (∀ a ∈ L.form.star, HasPoints P s a.1.val ∧ HasPoints P s a.2.val) ∧ Kept P s L) ∧ ∀ a ∈ f.last, HasWhole s.points.val a.1.val
def GroupsThere (l : ℕ) : Prop := l = 0 → ∀ w, Factor P f w → HasPoints P s w
def OpenThere : Prop := ∀ a ∈ f.last, ∀ u ∈ (step P a.2.val).public, HasWhole s.publics.val u.val
/-- The vector d holds the elements y. -/
def IsLams (d : store.Data) (y : List (Lam n)) : Prop := ∃ l, d = .L l ∧ List.Forall₂ (IsL n) l.val y

/-! ## How the code holds a claim -/
variable {W : Type} (val : W → ℕ)
/-- 256 words as an element, for words with the numbers val. -/
def elW (a : Array W 256#usize) : Lam n := along (genL n) 256 ((a.val.map val)[·]!)
/-- The lanes of the groups that the entries name, with and without their weights. -/
def leftLanes (c : check.ring.Side W) (x : ℕ → List (Lam n)) : List (Lam n) := c.entries.val.flatMap fun e => (List.range 256).map fun a =>
  (c.weights.val.map (elW n val)).getD e.weight.val 0 * genL n ^ a * (x e.left.val).getD (256 * e.group.val + a) 0
def rightLanes (c : check.ring.Side W) (x : ℕ → List (Lam n)) : List (Lam n) := c.entries.val.flatMap fun e => (List.range 256).map fun a =>
  (x e.right.val).getD (256 * e.group.val + a) 0
/-- c holds σ after l levels. -/
structure Carries (l : ℕ) (c : check.ring.Side W) (σ : Side (Lam n)) : Prop where
  ring : c.n.val = n ∧ IsSmall c.e (deg P) ∧ c.powers.val.map (elW n val) = (List.range (deg P)).map (zetaL (deg P) n ^ ·)
  lengths : c.x.val.length = c.y.val.length ∧ c.x.val.length + 256 * c.entries.val.length < 2 ^ 48
  entries : c.entries.val.length = (if f.blocks.val ≠ [] ∧ l = 0 then groups P f else 0) ∧ ∀ e ∈ c.entries.val,
    Factor P f e.left.val ∧ Factor P f e.right.val ∧ 256 * e.group.val < (node P e.left.val).count.val ∧
      256 * e.group.val < (node P e.right.val).count.val ∧ e.weight.val < c.weights.val.length
  others : c.others.val.map (elW n val) = σ.others.map (·.error (checkL n)) ∧ σ.others.length = f.further.val.length
  main : ∀ x, let p := σ.main x
    if f.blocks.val = [] then -elW n val c.z = p.error (checkL n)
    else c.x.val ≠ [] ∧ p.xw = c.x.val.map (elW n val) ∧ p.yw = c.y.val.map (elW n val) ∧ p.z = elW n val c.z ∧
      p.xs = leftLanes n val c x ∧ p.ys = rightLanes n c x

/-- The calls on words of one kind, for widths up to most. At a coin that is a node modulo 2 the claim stays as it was. The claim is not that
of one slot alone. -/
def CallsOn (I : lam.Word W) (most : ℕ) : Prop := ∀ n ≤ most, ∀ P f s, RingOk n P f →
  let x := seen n P s
  (∀ st t i without, f.alone = false → RowsThere P f s → Gives st t i → check.ring.Side.batch I P f s st without ⦃ c st' =>
    Carries n P f val 0 c (Side.batch P f x t i) ∧ Gives st' t (i + 32 * n * Side.weights P f) ⦄) ∧
  (∀ l c σ, l < f.blocks.val.length → Carries n P f val l c σ → GroupsThere P f s l →
    (∀ b : Usize, b.val = blocks f l → check.ring.Side.values I c s b ⦃ d => IsLams n d (σ.values x b.val) ⦄) ∧
    ∀ (kept : Slice lam.Lam) coin, kept.val.length = 2 * blocks f l - 2 → check.ring.Side.fold I c s kept coin ⦃ r c' =>
      if Meets (nodeL n) (elL n coin) then r = false ∧ c' = c
      else r = true ∧ Carries n P f val (l + 1) c' (σ.fold x (blocks f l) (kept.val.map (elL n)) (elL n coin)) ⦄) ∧
  ∀ c σ, Carries n P f val f.blocks.val.length c σ →
    (f.blocks.val ≠ [] → check.ring.Side.left I c ⦃ d => IsLams n d (σ.left x) ⦄) ∧
    (OpenThere P f s → check.ring.Side.tested I c P f s ⦃ d => IsLams n d (σ.tested P f x) ⦄)

/-- **The calls of check/ring.rs,** on words of 32 bits for n up to 32 and on words of 64 bits for n up to 56. -/
def RingChecked : Prop := Words64 →
  CallsOn (·.val) U32.Insts.Seed_engineLamWord 32 ∧ CallsOn (·.val) U64.Insts.Seed_engineLamWord 56

end Refine.SeedEngine.Batch.Check.Wide
