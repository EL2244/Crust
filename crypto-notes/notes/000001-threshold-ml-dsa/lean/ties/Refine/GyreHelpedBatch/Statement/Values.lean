import Rust.GyreHelpedBatch.Funs
import Refine.GyreHelped.Statement.Values
import GyreHelped.Engine.Statement.Game
/-! # Values of a batch as values of the model

Words below `q` hold elements of `ℤ/q`, as in the signing layer's tie. A stream of `hash.rs` is any value from which draws give
the elements that the oracle `O.values` lists for its label and parts. Read `Shares`, `Deal`, `Check` and `stepPlan` of the model's
engine first.

What all claims of this folder trust:
- The compiler, Charon, Aeneas and the edits of `code/tools/translate.py`, on the build with the feature `testing` off.
- `Rust/GyreHelpedBatch/Models.lean` models four calls by hand, two of them the crate's own: `make_room` (`Statement/Room` holds it
  against its translation) and `wipe_whole` (no claim).
- `Draws` asks that every stream gives values without end. The calls of `hash.rs` meet it only under a premise that nobody can
  discharge (`Statement/Hash`).
- `Holds` and `Rows` speak of words below `q` alone, and nothing is shown on erasure. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-! ## Streams -/

/-- The stream `s` gives `f 0, f 1, …`, one value at each draw. -/
def Yields (X : Streams) (s : X.Stream) (f : ℕ → Fq) : Prop :=
  ∃ σ : ℕ → X.Stream, σ 0 = s ∧ ∀ n, X.hash_uniform (σ n) ⦃ v s' => v.val = (f n).val ∧ s' = σ (n + 1) ⦄
/-- The outside calls `X` compute `O`, and a stream gives the values of `O` in order. -/
structure Draws (X : Streams) (O : Oracles) : Prop extends Plays X.toExt O where
  stream : ∀ l p, Input l p → X.hash_stream l p ⦃ s => Yields X s (O.values (bytes l.val) (parts p.val)) ⦄

/-! ## Lists, coins and shows -/

/-- The vectors `l` hold the lists `x`. -/
def Rows (l : List (alloc.vec.Vec U32)) (x : List (List Fq)) : Prop := List.Forall₂ (fun a y => Holds a.val y) l x
/-- Sixteen words hold an element of the field of coins. -/
def IsCoin (a : extension.Ext 16#usize) (x : Ext Fq) : Prop := Holds a.val (ofFn x)
/-- The arrays `l` hold the elements `x` of the field of coins. -/
def Coins (l : List (extension.Ext 16#usize)) (x : List (Ext Fq)) : Prop := List.Forall₂ IsCoin l x
/-- The value `s` holds the pairs and the low part of the show `x`. -/
structure IsShow (s : shows.Show) (x : Show Fq) : Prop where
  left : Holds (s.pairs.val.map (·.1)) (x.pairs.map (·.1))
  right : Holds (s.pairs.val.map (·.2)) (x.pairs.map (·.2))
  lin : s.lin.val = x.lin.val
/-- The value `w` holds the weights from `κ` lanes to the point `t`. -/
def IsView (κ : ℕ) (w : shows.View) (t : Fq) : Prop := Holds w.row.val (ofFn fun s : Fin κ => (laneBasis s).eval t)

/-! ## The tables of a geometry -/

/-- The shapes that the crate takes: those of the model with 2 to 128 helpers. -/
def Valid (g : Geometry) : Prop := g.Ok ∧ 2 ≤ g.M ∧ g.M ≤ 128
/-- The `n` helpers from `start` on, cyclically and in order. -/
def cycle (M start n : ℕ) : List (Fin M) :=
  (List.range n).filterMap fun t => if h : (start + t) % M < M then some ⟨_, h⟩ else none
/-- The weight of helper `j`'s point in helper `a`'s point of a cover of dealer `i`. -/
def coverWeight (g : Geometry) (i a j : Fin g.M) : Fq :=
  if j ∈ Deal.solved g i then 0 else
    (Lagrange.interpolate ((univ \ Deal.solved g i).disjSum univ) (Deal.node g) (Sum.elim (Pi.single j 1) 0)).eval (helperPt a)
/-- The value `x` holds the shape `g` and its public weights. -/
structure IsGeometry (x : pack.Geometry) (g : Geometry) : Prop where
  valid : Valid g
  shape : nats [x.m, x.h, x.k, x.d] = [g.M, g.h, g.κ, g.D₀]
  toLanes : Rows x.to_lanes.val (ofFn fun s : Fin g.κ => ofFn fun a : Fin g.M => helperWeight univ a (lanePt s))
  toPoints : Rows x.to_points.val (ofFn fun j : Fin g.M => ofFn fun s : Fin g.κ => (laneBasis s).eval (helperPt j))
  seeded : x.seeded.val.map (nats ·.val) = ofFn fun i : Fin g.M => (cycle g.M (i + 1) (g.D₀ + 1)).map (·.val)
  fill : List.Forall₂ (fun v (i : Fin g.M) => Rows v.val (ofFn fun j => if j ∈ Deal.seeded g i then [] else
    (cycle g.M (i + 1) (g.D₀ + 1)).map fun b => helperWeight (Deal.seeded g i) b (helperPt j))) x.fill.val (List.finRange g.M)
  solved : x.solved.val.map (nats ·.val) = ofFn fun i : Fin g.M => (cycle g.M i g.κ).map (·.val)
  cover : List.Forall₂ (fun v (i : Fin g.M) => Rows v.val ((cycle g.M i g.κ).map fun a => ofFn (coverWeight g i a))) x.cover.val
    (List.finRange g.M)
  extract : Rows x.extract.val (ofFn fun o : Fin (g.M - g.h) => ofFn fun i : Fin g.M => helperPt i ^ o.val)

/-! ## Programs -/

/-- What a program declares: its fresh values, its kept shows and its opened shows. -/
structure Sizes where (fresh kept opened : ℕ)
/-- Its random sharings (fresh values, then masks) and its covers. -/
def Sizes.randoms (z : Sizes) : ℕ := z.fresh + z.kept
def Sizes.covers (z : Sizes) : ℕ := z.kept + z.opened
/-- The masks of a round: the next places of the tape from `i` on for kept shows, and zero for opened ones. -/
def masks (τ : ℕ → Fq) : ℕ → List shows.Show → List Fq
  | _, [] => []
  | i, s :: l => if s.kind = .Keep then τ i :: masks τ (i + 1) l else 0 :: masks τ i l
/-- The kept shows of a round. -/
def keptIn (v : List shows.Show) : ℕ := v.countP fun s => s.kind = .Keep
/-- The shows `v` of the crate, less their masks, are the shows `x` of the model. -/
def Asks (τ : ℕ → Fq) (i : ℕ) (v : List shows.Show) (x : List (Show Fq)) : Prop :=
  List.Forall₂ (fun (s : shows.Show × Fq) (y : Show Fq) => IsShow s.1 ⟨y.pairs, y.lin + s.2⟩ ∧ Small y.pairs) (v.zip (masks τ i v)) x
variable {κ : ℕ} (pub : (Fin κ → Fq) →ₗ[Fq] Fq)
/-- What comes back for the shows `v` after the lanes `o` opened: the new point of a kept show, or the lanes and their point. -/
def Answers (τ : ℕ → Fq) (i : ℕ) (v : List shows.Show) (o : List (Fin κ → Fq)) (outs : List shows.Out) : Prop :=
  List.Forall₂ (fun (s : (shows.Show × Fq) × (Fin κ → Fq)) out => if s.1.1.kind = .Keep then ∃ p, out = .Kept p ∧ p.val = (kept pub s.1.2 s.2).val
    else ∃ w p, out = .Opened w p ∧ Holds w.val (ofFn s.2) ∧ p.val = (pub s.2).val) ((v.zip (masks τ i v)).zip o) outs
variable {P α : Type} (I : shows.Program P) (z : Sizes) (Y : P → α → Prop) (τ : ℕ → Fq)
/-- The program has taken no more fresh values than it declares. -/
def Within (p : P) (f : shows.Fresh) : Prop := f.next.val ≤ z.fresh ∧ I.fresh p ⦃ n => n.val = z.fresh ⦄
/-- From its state `p`, with `i` places of the tape and `j` covers used, the program asks the shows of the circuit round by
round, on any opened lanes and within its counts, and ends in a state that holds the circuit's result. -/
def Runs : Circ κ Fq α → P → shows.Fresh → ℕ → ℕ → Prop
  | .ret a, p, f, _, _ => I.ask p f ⦃ v p' f' => v.val = [] ∧ Within I z p' f' ∧ Y p' a ⦄
  | .ask x k, p, f, i, j => I.ask p f ⦃ v p' f' => x ≠ [] ∧ Within I z p' f' ∧ Asks τ i v.val x ∧
      i + keptIn v.val ≤ z.randoms ∧ j + x.length ≤ z.covers ∧
      ∀ o (outs : Slice shows.Out), o.length = x.length → Answers pub τ i v.val o outs.val →
        I.take p' outs ⦃ p'' => Runs (k o) p'' f' (i + keptIn v.val) (j + x.length) ⦄ ⦄
/-- The program `p` declares `z`, and if that is within the cap of a batch it runs the circuit `c τ` on each tape `τ`. -/
structure Implements (p : P) (c : (ℕ → Fq) → Circ κ Fq α) : Prop where
  fresh : I.fresh p ⦃ n => n.val = z.fresh ⦄
  shows : I.shows p ⦃ a => nats a.val = [z.kept, z.opened] ⦄
  small : z.randoms + z.covers < 2 ^ 60
  runs : z.randoms + z.covers ≤ 2 ^ 24 → ∀ τ (f : gyre_helped.shows.Fresh), Holds f.values.val ((List.range z.fresh).map τ) →
    f.next.val = 0 → Runs pub I z Y τ (c τ) p f z.fresh 0
end Refine.GyreHelpedBatch
