import Refine.GraupelKeygen.Statement.Program
import Refine.MoulinUnaided.Proof.Program.Bits
import Refine.MoulinUnaided.Proof.Program.Small
/-! # How the code's tables and states read -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)

theorem cell_eq : Prog.cell = cell := rfl
/-- The values that the lines open, and the lines before round n. -/
def total (ls : List Line) : ℕ := (ls.map Line.len).sum
def before (n : ℕ) : List Line := (List.range' 4 (n - 4)).flatMap rounds

/-! ## The placement -/
structure StacksAre (S : mac.Stacks) : Prop where
  first : nats S.first.val = (List.range 6).map (6 * ·)
  masks : nats S.masks.val = (List.range 6).map fun _ => 3
/-- The set holds n rows of w masks each, on the places from first on. -/
structure Sited (S : mac.Placed) (n w first : ℕ) : Prop where
  stacked : StacksAre S.stacks
  rows : S.rows.val = n
  masks : S.masks.val = w
  starts : nats S.starts.val = (List.range (n + 1)).map (w / 3 * ·)
  places : nats S.places.val = (List.range (n * (w / 3))).map (first + ·)
  links : S.links.val.length = n * (w / 3)
  carried : S.carried.val.length = n * w
/-- The long row notes where its ties and links opened, for the lines among ls. -/
structure Carried (S : mac.Placed) (ls : List Line) : Prop extends Sited S 1 256974 0 where
  tie : ∀ k < 256974, S.carried.val[k]!.val = (carrier k).elim U32.max fun y => if y.1 ∈ ls then y.1.start + y.2 else U32.max
  link : .links ∈ ls → ∀ u, 0 < u → u < 85658 → S.links.val[u]!.val = Line.links.start + 3 * (u - 1)
def Bare (S : mac.Placed) : Prop := Sited S 16 3 85658 ∧ ∀ a ∈ S.carried.val, a.val = U32.max
def SetsAre (v : List mac.Placed) (ls : List Line) : Prop := ∃ A B, v = [A, B] ∧ Carried A ls ∧ Bare B
structure PlacementIs (pl : graupel_keygen.placement.Placement) : Prop where
  layout : LayoutIs pl.layout 95 pairs shown
  tosses : pl.layout.tosses.val = 3
  attempts : pl.layout.attempts.val = 0
  sets : SetsAre pl.sets.val []
  twins : pl.twins.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) = (List.range 343680).map fun t => (twin t 0, twin t 1)
  free : nats pl.free.val = (List.range 347409).map free
  twin_starts : nats pl.twin_starts.val = [0, 153728, 159360]
  free_starts : nats pl.free_starts.val = [0, 163464]
/-- A pair joins the places a and b, and their product lies at prod a b. -/
def Meets (a b : ℕ) : Prop := ∃ j < 108, Joins pairs j a b ∧ Joins pairs j b a ∧ prod a b = 16384 * (95 + j) + a % 16384

/-! ## The program -/
variable (R : Prog.Run) (p : program.Program)
/-- The program has opened the lines ls, and heard values of them have returned. -/
structure St (ls : List Line) (heard c : ℕ) : Prop where
  good : Good R p
  layout : LayoutIs p.layout 95 pairs shown
  opens : opens R p = shown.map cell ++ forms R.vals ls
  used : ∀ s, Used p s → ∃ l ∈ ls, ∃ i < l.len, l.mask i = some s
  heard : p.values.val.length = shown.length + heard
  size : size p ≤ c
/-- From p to p' the lines ms open, at the cost d. -/
structure Go (p' : program.Program) (ls ms : List Line) (heard c d : ℕ) : Prop where
  later : Later R p p'
  st : St R p' (ls ++ ms) heard (c + d)
/-- The masks of squares, of which used are taken. -/
def MasksAt (m : gadgets.Masks) (used : ℕ) : Prop := At p m.slots 183945 (fun i => free (163464 + i)) ∧ m.used.val = used
structure TritsAre (t : gadgets.Trits) : Prop where
  a : At p t.a 5632 fun i => twin (153728 + i) 1
  squares : At p t.squares 5632 fun i => prod (twin (153728 + i) 1) (twin (153728 + i) 1)
  cubes : Has R p t.cubes 5632 (cube R.vals)
/-- The segments of one comparison. The equal of the last one is never read. -/
def SegsAre (l : List gadgets.Segment) (x : List (Val × Val)) (rdy : Prop) : Prop := l.length = x.length ∧ ∀ j < l.length,
  (Is R p l[j]!.below (x.getD j 0).1 ∧ (rdy → Rdy p l[j]!.below.val)) ∧
    (j + 1 < l.length → Is R p l[j]!.equal (x.getD j 0).2 ∧ (rdy → Rdy p l[j]!.equal.val))
def CmpsAre (C : gadgets.Comparisons) (xs : List (List (Val × Val))) (rdy : Prop) : Prop :=
  List.Forall₂ (fun l x => SegsAre R p l.val x rdy) C.lists.val xs
/-- The list holds n vectors of len wires each, which denote X. -/
def Each (v : List program.Wires) (n len : ℕ) (X : ℕ → ℕ → Val) : Prop := v.length = n ∧ ∀ k < n, Has R p v[k]! len (X k)
def AllRdy (v : List program.Wires) : Prop := ∀ w ∈ v, Rdys p w
/-- The rows v hold the matrix M. -/
def Mat {m n : ℕ} (v : List (alloc.vec.Vec U64)) (M : Matrix (Fin m) (Fin n) Fp) : Prop :=
  v.length = m ∧ ∀ i < m, Fps v[i]!.val n (entry M i)
structure MapsAre (m : graupel_keygen.slots.Maps) : Prop where
  (to_points : Mat m.to_points.val toPoints) (from_points : Mat m.from_points.val fromPoints)
  (to_parts : Mat m.to_parts.val toParts) (from_parts : Mat m.from_parts.val fromParts)
structure ThinIs (t : graupel_keygen.program.Thinning) (s : ℕ) : Prop where
  sources : At p t.sources 61440 fun i => twin (159360 + 61440 * s + i) 0
  masks : At p t.masks 61440 fun i => twin (159360 + 61440 * s + i) 1
  inverses : Holds p t.inverses 61440 fun i => (MoulinUnaided.Box.root (sq R.vals (twin (159360 + 61440 * s + i) 0)))⁻¹

/-- The state once the rounds before n have been put into the program. -/
structure Inv (n : ℕ) (s : graupel_keygen.program.Secrets) : Prop where
  round : s.round.val + 4 = n
  sets : SetsAre s.sets.val (before n)
  maps : MapsAre s.maps
  squares : MasksAt p s.squares (total ((before n).filter Line.Squares))
  products : At p s.products.val[0]! 153728 (twin · 0) ∧ At p s.products.val[1]! 153728 (twin · 1)
  thinning : ∀ j < 3, ∃ t, s.thinning.val[j]? = some t ∧ ThinIs R p t j
  trit_twins : At p s.trit_twins.val[0]! 5632 (fun i => twin (153728 + i) 0) ∧ At p s.trit_twins.val[1]! 5632 fun i => twin (153728 + i) 1
  sk : Has R p s.sk 61440 (sk R.vals (min (n - 4) 3))
  okey : Has R p s.ok 15360 (okey R.vals)
  lockKey : Has R p s.g 4800 (lockKey R.vals)
  candidates : Each R p s.tests.candidates.val 6 44 (bitOf R.vals) ∧ ∀ w ∈ s.tests.candidates.val, InRow w
  start : n = 4 → Rdys p s.sk ∧ Rdys p s.ok ∧ Rdys p s.g ∧ AllRdy p s.tests.candidates.val ∧ s.lock_products.val = [] ∧
    s.tests.pairs.val = []
  pairs : 5 ≤ n → Each R p s.tests.pairs.val 6 22 (pair R.vals)
  trits : n = 5 ∨ n = 6 → TritsAre R p s.trits
  cubes : n = 6 → s.trits.opened.first.val = Line.cubes.start
  locks : n = 5 → Each R p s.lock_products.val 5 30464 fun j i => times R.vals (.lock j) (30464 * j + i) i
  mirror : n = 7 → Has R p s.correlation 1408 fun i => times R.vals .mirror (152320 + i) i
  points : n = 8 → Has R p s.square_points 121856 (square R.vals .points)
  gram : 8 ≤ n → Has R p s.a 128 (gram R.vals) ∧ Has R p s.a_squares 127 (square R.vals .squares)
  norm : 9 ≤ n → Has R p s.norm_squares 61440 (square R.vals .norm)
  ranges : CmpsAre R p s.tests.ranges (if n ≤ 5 then [] else (List.range 6).map (ranges R.vals · (min (n - 5) 5))) False
  good : n = 11 → s.tests.in_range.first.val = Line.good.start
  chosen : 12 ≤ n → nats s.tests.chosen.val = [chosen R.vals 0, chosen R.vals 1] ∧ chosen R.vals 0 < 6 ∧ chosen R.vals 1 < 6 ∧
    s.tests.masked.first.val = Line.masked.start
  ends : CmpsAre R p s.tests.ends (if n ≤ 12 then [] else (List.range 4).map (ends R.vals · (min (n - 12) 5))) False

variable [graupel_keygen.Ext]
/-- Stage n makes the tests of the round before and opens the lines of its own. -/
def Stage (n : ℕ) : Prop := ∀ s p, St R p (before n) (total (before n)) (2 ^ 26 * n) → (4 < n → p.waiting.val = []) → Inv R p n s →
  graupel_keygen.program.Secrets.stage s p ⦃ y => match test R.vals (n - 1) with
    | .ok _ => y.1 = .Ok true ∧ Go R p y.2.2 (before n) (rounds n) (total (before n)) (2 ^ 26 * n) (2 ^ 26) ∧ Inv R y.2.2 (n + 1) y.2.1
    | .error e => y.1 = .Err e ⦄
end Refine.GraupelKeygen.Program
