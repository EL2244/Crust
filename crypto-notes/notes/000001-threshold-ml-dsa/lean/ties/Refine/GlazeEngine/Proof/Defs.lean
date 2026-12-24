import Refine.GlazeEngine.Statement.Program
import Refine.MoulinUnaided.Proof.Program.Forms
import Refine.MoulinUnaided.Proof.Program.Opens
import Refine.MoulinUnaided.Proof.Program.Bits
import Glaze.Game.Proof.Engine.Masks
import Glaze.Game.Proof.Engine.Place
/-! # How the code's placement and states read -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_engine Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.OnEngine
open _root_.Glaze.Game.OnEngine.Sign _root_.Glaze.Game.OnEngine.Fresh

variable (r : Request)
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
def last : ℕ := max (r.n - 2) 5
/-- The openings under one mask, in one round, before round s, and in all rounds. -/
def line (m : Fresh) : List (Fresh × ℕ) := (List.range r.A).map (m, ·)
def round (s : ℕ) : List (Fresh × ℕ) := Glaze.Game.OnEngine.opens r.n s ×ˢ List.range r.A
def before (s : ℕ) : List (Fresh × ℕ) := (List.range s).flatMap (round r)
def order : List (Fresh × ℕ) := before r (last r + 1)
/-- The number of an opening among all opened values. -/
def number (y : Fresh × ℕ) : ℕ := (shownSlots r).length + (order r).idxOf y
variable (V : ℕ → Fp)
/-- What the program reads in the sequence V of all opened values. -/
def squares (p : Fin 192) (c : Moulin.Engine.Cell) : Fp := if (p, c) ∈ shownSlots r then V ((shownSlots r).idxOf (p, c)) else 0
def told (y : Fresh × ℕ) : Fp := if y ∈ order r then V (number r y) else 0
def wires (k : ℕ) : Wires := r.wires (squares r V) (told r V) k
def masked (y : Fresh × ℕ) : Form := (wires r V y.2).carried r.n r.far y.1 - (wires r V y.2).x y.1
/-- Each square has a root that is not 0. -/
def Rooted : Prop := ∀ k < r.A, ∀ s ∈ signs r.n, root (Function.uncurry (squares r V) (r.square k s)) ≠ 0

/-! ## The placement -/
def signOf : place.Sign → Sign | .Chain i => bit i.val | .Index i => index i.val
/-- The number of a sign among the signs of an attempt. -/
def signNo : Sign → ℕ | bit i => i | index i => r.n + i
structure PlacementIs (pl : place.Placement) : Prop where
  fits : Fits r
  attempts : pl.attempts.val = r.A
  chain : pl.chain.val = r.n
  layout : LayoutIs pl.layout (cts r) r.pairs (shownAt r)
  tosses : pl.layout.tosses.val = 3
  room : pl.layout.attempts.val = 0
  starts : nats pl.stacks.first.val = (List.range (r.groups .row)).map (6 * ·)
  masks : nats pl.stacks.masks.val = (List.range (r.groups .row)).map fun _ => 3
  first : nats pl.first.val = [r.first .one 0, r.first .pair 0, r.first .base 0, r.first .five 0]
  groups : nats pl.groups.val = [r.groups .one, r.groups .pair, r.groups .base, r.groups .five]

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
  coefficients : Fps g.coefficients.val 128 coef
/-- The inverse roots of the first n signs, in the state and in the store. -/
structure Roots (g : gates.Gates) (n : ℕ) : Prop where
  lengths : g.inverses.val.length = n ∧ g.stored.val.length = n
  each : ∀ s ∈ signs r.n, signNo r s < n → (∃ v ∈ g.inverses.val[signNo r s]?, Fps v.val r.A fun k => (wires r R.vals k).inv s) ∧
    ∃ x ∈ g.stored.val[signNo r s]?, Holds p x r.A fun k => (wires r R.vals k).inv s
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
/-- The state before stage s. -/
structure Inv (s : ℕ) (g : gates.Gates) : Prop where
  core : Core r g
  stage : g.stage.val = s
  roots : Roots r R p g (if s = 0 then 0 else r.n + 7)
  chain : 1 ≤ s → Chain r R p g s
  links : 1 ≤ s → ∀ l < 3, ∃ o ∈ g.links.val[l]?, o.first.val = number r (key true l, 0)
  three : s = 1 → Three r R p g
  leaves : s = 2 → Level r R p g.level.val 8 fun i w => w.leaf (i / 4) (i / 2 % 2) (i % 2)
  nodes : s = 3 → Level r R p g.level.val 4 fun i w => w.node (i / 2) (i % 2)
  sides : s = 4 → Level r R p g.level.val 2 fun i w => w.side i
  table : 5 ≤ s → Level r R p g.level.val 1 fun _ w => w.side 0 + w.times (index 3) 0
  tie : last r < s → Lanes r R p g.e (·.E r.n r.far) ∧ g.tie.first.val = number r (mask 0, 0)
/-- A bound on the size of the program before stage s. -/
def cost (s : ℕ) : ℕ := 2 ^ 26 * (s + 1)
end Refine.GlazeEngine.Prog
