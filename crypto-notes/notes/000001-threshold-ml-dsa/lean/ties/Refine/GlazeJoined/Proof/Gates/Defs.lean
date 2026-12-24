import Refine.GlazeJoined.Statement.Program
import Refine.MoulinUnaided.Proof.Program.Forms
import Refine.MoulinUnaided.Proof.Program.Opens
import Refine.MoulinUnaided.Proof.Program.Bits
import Glaze.Joined.Proof.Engine.Masks
import Glaze.Joined.Proof.Engine.Fits
/-! # How the code's placement and states read -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.JoinedGates.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_joined Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.Joined.OnEngine
open _root_.Glaze.Game.Joined.OnEngine.Sign _root_.Glaze.Game.Joined.OnEngine.Fresh

export Refine.GlazeJoined.Pooled (cts placeOf Inside shownSlots holder cells first Mine Weighs Leaves Stages LaidOut walk run Places Meet Seen Left
  columnsOf Columns)
variable (r : Request)
/-- The pool lies within the engine's caps. -/
def Fits : Prop := 0 < r.A ∧ 3 ≤ r.n ∧ cts r ≤ 176 ∧ r.pairs.length ≤ 192
/-! ## Places and forms -/
/-- The wire of the constant, of a fresh value and of a product of attempt k, and the opened squares. -/
def oneOf : ℕ := 16384 * (cts r + r.pairs.length)
def addr (k : ℕ) (x : Fresh) : ℕ := 16384 * (r.place k x).1 + (r.place k x).2
def prodAt (k : ℕ) (x y : Fresh) : ℕ := 16384 * (cts r + r.pairs.idxOf ((r.place k x).1, (r.place k y).1)) + (r.place k x).2
def shownAt : List ℕ := (shownSlots r).map fun x => placeOf r (.inr x)
/-- A form as a function of the base values. -/
def val : Form →ₗ[Fp] Val := LinearMap.pi fun σ => onWith (fun v => if Inside r v then σ (placeOf r v) else 0) (σ (oneOf r))
def shares : Mine → ℕ → Fp
  | some (a, b, least), w => if w < oneOf r then (a ++ b).getD w 0 else if w = oneOf r then least.toNat else 0
  | none, _ => 0

/-! ## The order of openings -/
/-- The openings under one mask, in one round, before round s, and in all rounds. -/
def line (m : Fresh) : List (Fresh × ℕ) := (List.range r.A).map (m, ·)
def round (s : ℕ) : List (Fresh × ℕ) := Glaze.Game.Joined.OnEngine.opens r.n r.w s ×ˢ List.range r.A
def before (s : ℕ) : List (Fresh × ℕ) := (List.range s).flatMap (round r)
def order : List (Fresh × ℕ) := before r r.R
/-- The number of an opening among all opened values. -/
def number (y : Fresh × ℕ) : ℕ := (shownSlots r).length + (order r).idxOf y
variable (V : ℕ → Fp)
/-- What the program reads in the sequence V of all opened values. -/
def squares (p : Fin 192) (c : Moulin.Engine.Cell) : Fp := if (p, c) ∈ shownSlots r then V ((shownSlots r).idxOf (p, c)) else 0
def told (y : Fresh × ℕ) : Fp := if y ∈ order r then V (number r y) else 0
def wires (k : ℕ) : Wires := r.wires (squares r V) (told r V) k
def masked (y : Fresh × ℕ) : Form := (wires r V y.2).carried r.n r.far r.w y.1 - (wires r V y.2).x y.1
/-- Each square has a root that is not 0. -/
def Rooted : Prop := ∀ k < r.A, ∀ s ∈ signs r.n r.w, root (Function.uncurry (squares r V) (r.square k s)) ≠ 0

/-! ## The placement -/
def signOf : place.Sign → Sign | .Chain i => bit i.val | .Index i => index i.val
/-- The number of a sign among the signs of an attempt. -/
def signNo : Sign → ℕ | bit i => i | index i => r.n + i
/-- The kinds with signs, and the sources and twins of a group. -/
def kindAt (i : ℕ) : Kind := [Kind.one, .pair, .base, .upper, .four].getD i .four
def sourcesOf : Kind → ℕ | .pair => 2 | .base => 3 | _ => 1
def twinsOf (w : Bool) : Kind → ℕ | .one | .base => 1 | .upper => 3 + 2 * w.toNat | .four => 4 | _ => 0
def ShapeIs (a : Std.Array (Std.Array Usize 3#usize) 5#usize) : Prop := ∀ i < 5, a.val[i]!.val[0]!.val = sourcesOf (kindAt i) ∧
  a.val[i]!.val[1]!.val = twinsOf r.w (kindAt i) ∧ a.val[i]!.val[2]!.val = (kindAt i).units r.n r.w
structure PlacementIs (pl : place.Placement) : Prop where
  fits : Fits r
  attempts : pl.coins.val = r.A
  chain : pl.chain.val = r.n
  index : pl.index.val = 6 + r.w.toNat
  layout : LayoutIs pl.layout (cts r) r.pairs (shownAt r)
  tosses : pl.layout.tosses.val = 3
  room : pl.layout.attempts.val = 0
  shape : ShapeIs r pl.shape
  first : ∀ i < 5, pl.first.val[i]!.val = r.first (kindAt i) 0

/-! ## The program -/
variable (R : Prog.Run) (p : program.Program)
/-- The program has opened ls, and heard values of these have returned. -/
structure St (ls : List (Fresh × ℕ)) (heard c : ℕ) : Prop where
  good : Good R p
  layout : LayoutIs p.layout (cts r) r.pairs (shownAt r)
  opens : Prog.opens R p = (shownAt r).map cell ++ ls.map (val r ∘ masked r R.vals)
  used : ∀ s, Used p s → ∃ y ∈ ls, s = addr r y.2 y.1
  heard : p.values.val.length = (shownSlots r).length + heard
  size : size p ≤ c
/-- From p to p' the openings ms are added, at the cost d. -/
structure Go (p' : program.Program) (ls ms : List (Fresh × ℕ)) (heard c d : ℕ) : Prop where
  later : Later R p p'
  st : St r R p' (ls ++ ms) heard (c + d)
/-- The vector holds the form F of each attempt. -/
abbrev Lanes (ws : program.Wires) (F : Wires → Form) : Prop := Has R p ws r.A fun k => val r (F (wires r R.vals k))
/-- The products of the sources of two signs, with the products of their inverse roots. -/
def Both (x : program.Wires × program.Stored) (s t : Sign) : Prop :=
  Lanes r R p x.1 (·.xx (source s) (source t)) ∧ Rdys p x.1 ∧ Holds p x.2 r.A fun k => (wires r R.vals k).inv s * (wires r R.vals k).inv t
/-- What no stage changes. -/
structure Core (g : gates.Gates) : Prop where
  placed : PlacementIs r g.place
  short : r.n ≤ 23
  far : g.far.val < Moulin.P ∧ (g.far.val : Fp) = r.far
  coefficients : Fps g.coefficients.val (2 ^ (6 + r.w.toNat)) (coef r.w)
/-- The inverse roots of the first n signs, in the state and in the store. -/
structure Roots (g : gates.Gates) (n : ℕ) : Prop where
  lengths : g.inverses.val.length = n ∧ g.stored.val.length = n
  each : ∀ s ∈ signs r.n r.w, signNo r s < n → (∃ v ∈ g.inverses.val[signNo r s]?, Fps v.val r.A fun k => (wires r R.vals k).inv s) ∧
    ∃ x ∈ g.stored.val[signNo r s]?, Holds p x r.A fun k => (wires r R.vals k).inv s
/-- The inverse roots of all signs in the store. -/
def Kept (g : gates.Gates) : Prop :=
  ∀ s ∈ signs r.n r.w, ∃ x ∈ g.stored.val[signNo r s]?, Holds p x r.A fun k => (wires r R.vals k).inv s
/-- The chain after d rounds. -/
structure Chain (g : gates.Gates) (d : ℕ) : Prop where
  next : g.next_bit.map (·.val) = if d + 3 ≤ r.n then some (r.n - 3 - d) else none
  value : Lanes r R p g.chain (·.chain r.n r.far (min d (r.n - 2)))
/-- The first three signs: their products in pairs, and the product of all three. -/
structure Three (g : gates.Gates) : Prop where
  pairs : ∃ a b c, g.pairs.val = [a, b, c] ∧ Both r R p a (index 0) (index 1) ∧ Both r R p b (index 0) (index 2) ∧ Both r R p c (index 1) (index 2)
  triple : Lanes r R p g.triple (·.times (index 2) 0)
/-- The list holds n vectors, with the forms F. -/
def Level (v : List program.Wires) (n : ℕ) (F : ℕ → Wires → Form) : Prop := v.length = n ∧ ∀ i < n, Lanes r R p v[i]! (F i)
/-- What the levels of the comb hold before stage s. -/
def Levels (s : ℕ) (v : List program.Wires) : Prop :=
  (s = 2 ∧ r.w = true → Level r R p v 8 fun i w => w.leaf r.w (i / 4) (i % 4)) ∧
  (s = 2 + r.w.toNat → Level r R p v 4 fun i w => w.node r.w (i / 2) (i % 2)) ∧ (s = 3 + r.w.toNat → Level r R p v 2 fun i w => w.side r.w i) ∧
  (4 + r.w.toNat ≤ s → Level r R p v 1 fun _ w => w.side r.w 0 + w.times (index 3) 0)
/-- The state before stage s. -/
structure Inv (s : ℕ) (g : gates.Gates) : Prop where
  core : Core r g
  stage : g.stage.val = s
  roots : s = 0 → Roots r R p g 0
  kept : 1 ≤ s → Kept r R p g
  chain : 1 ≤ s → Chain r R p g s
  three : s = 1 → Three r R p g
  levels : Levels r R p s g.level.val
/-- A bound on the size of the program before stage s. -/
def cost (s : ℕ) : ℕ := 2 ^ 26 * (s + 1)
end Refine.JoinedGates.Prog
