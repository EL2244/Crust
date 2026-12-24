import Refine.Frazil.Statement.Batch
import Refine.Frazil.Statement.Levers
/-! # The program of a batch

Sections 4, 11 and 12 of specs/frazil.md: the list of sources and places, as a script of calls of the engine. The state holds the
program so far and the set of all holders. -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.batch (Lift Nonces Kits Layout)
open frazil.tables (Table Constants)
open seed_engine.program (Plan Program Wire Public)
open Script Tables

deriving instance Inhabited for Table, tables.levers.Deeper
abbrev Builds := StateT batch.Builder Result
/-- Calls on the program, which may read the set of all holders. -/
def call {α : Type} (f : ℕ → Calls α) : Builds α := fun b => (fun x => (x.1, { b with program := x.2 })) <$> f b.all.val b.program
/-- All holders send each kept place of a circuit. -/
def gates : Ops Builds Wire := ⟨fun l one => call fun _ c => Program.sum_of c (slice l) one, fun l x => call (keep ⟨vector l, x, none⟩)⟩
def fair (count lanes : ℕ) : Builds (List Wire) := (List.range count).mapM fun _ => call fun _ => source .Bit lanes
/-- A lift modulo 2^n has a source, and the open square unless n is 1. -/
def newLift (n lanes : ℕ) : Builds Lift := call fun all => do
  let ρ ← source (.Z (word n)) lanes
  if 1 < n then (⟨ρ, some ·, none⟩) <$> opens (product ρ ρ ρ) all else pure ⟨ρ, none, none⟩
/-- Lifts modulo 2^n, 2^(n - 1) and on. -/
def newLifts (n count lanes : ℕ) : Builds (List Lift) := (List.range count).mapM fun i => newLift (n - i) lanes
/-- Keeps each form, with a further term, under the lift at its place. It gives the lifts and the last round. -/
def under (further : Option Wire) : List (Form Wire) → List Lift → Builds (List Lift × ℕ)
  | t :: forms, l :: lifts => do
    let x ← close gates t further
    let e ← call fun all => keepUnder ⟨vector x.1, x.2, none⟩ all l.drawn
    let round ← call fun _ => readyAt e
    let rest ← under further forms lifts
    pure ({ l with kept := some e } :: rest.1, max round rest.2)
  | _, lifts => pure (lifts, 0)
/-- The forms of the w binary digits of the value that an alias table draws. -/
def digitForms (T : Table) (w : ℕ) (bits : List Wire) : Builds (List (Form Wire)) :=
  «alias» gates T ((List.range w).map fun i x => x < 2 ^ w ∧ x.testBit i) (bits.take w) (bits.drop w)

variable (p : Profile) (k : Constants) (o : Order)
/-- Part a: fair bits, the lifts with the sign last, the circuit, and the bits m_i ⊕ s under their lifts. -/
def part (a lanes : ℕ) : Builds (List Lift × ℕ) := do
  let (w, T) := (4 + a, k.cells.val[a]!)
  let bits ← fair (w + T.bits.val) lanes
  let lifts ← newLifts (ringBits p a) w lanes
  let sign ← newLift (ringBits p a) lanes
  let forms ← (if o.short then digitForms T w bits else rows gates (nats (k.rows.val[a]!).val) (bits.take (w - 1)) (bits.drop (w - 1)))
  under (some (← call fun _ => low sign.drawn)) forms (lifts ++ [sign])

/-! ### With (D) or (A) -/
/-- All holders send each open place. -/
def lanesOf : Wide Builds Wire Public := { gates with
  join := fun l => call fun _ c => Program.concat c (slice (l.map fun x => (x.1, word x.2.1, word x.2.2)))
  «open» := fun x => call (opens (linear x))
  times := fun x e => call fun _ c => Program.and c x e }
/-- The deeper table of part a. -/
def deeper (a : ℕ) : tables.levers.Deeper :=
  if h : ∃ D, tables.levers.tables p.row (decide (Pulls p 1)) = .ok D then h.choose.val[a]! else default
/-- The sources of the places and of the coins. -/
def sourcesOf (short : Bool) (a lanes : ℕ) : Builds (List Wire × List Wire) :=
  let (w, T) := (4 + a, deeper p a)
  if ¬ Pulls p 0 then (·, []) <$> fair (w + k.cells.val[a]!.bits.val) lanes
  else if short then (·, []) <$> fair (w + T.cells.bits.val) lanes
  else do
    let own ← fair (w + 15 + if Split T w then 1 else 0) lanes
    (own, ·) <$> fair (w + T.cells.bits.val - 17) (5 * lanes / 64)
/-- The forms of the bits of a magnitude. -/
def magnitudes (short : Bool) (a : ℕ) (x : List Wire × List Wire) : Builds (List (Form Wire)) :=
  let (w, T) := (4 + a, deeper p a)
  if short then digitForms (if Pulls p 0 then T.cells else k.cells.val[a]!) w x.1
  else if Pulls p 0 then do
    let lanes ← call fun _ c => (·, c) <$> Program.count c x.1[0]!
    shared lanesOf (lanes.val / 64) T w x.1 x.2
  else rows gates (nats (k.rows.val[a]!).val) (x.1.take (w - 1)) (x.1.drop (w - 1))
/-- Squares, with lifts on n_a bits and the sign on n_a - h w. -/
def squared (a lanes : ℕ) : Builds ((List Lift × ℕ) × batch.levers.Added) := do
  let (w, n) := (4 + a, ringBits p a - half p)
  let bits ← sourcesOf p k o.short a lanes
  let lifts ← newLifts n w lanes
  let sign ← newLift (n - half p * w) lanes
  let forms ← magnitudes p k o.short a bits
  (·, ⟨vector [], vector []⟩) <$> under (some (← call fun _ => low sign.drawn)) forms (lifts ++ [sign])
/-- Adders: the sign, the pieces by column and then by holder, the kept bits, the columns, and the top step under its lifts. -/
def added (a lanes : ℕ) : Builds ((List Lift × ℕ) × batch.levers.Added) := do
  let (w, n) := (4 + a, ringBits p a - half p - (4 + a) - 1)
  let bits ← sourcesOf p k false a lanes
  let sign ← fair 1 lanes
  let pieces ← (List.range ((w + 1) * p.n.val)).mapM fun c => call fun _ P => Program.source P (.One (set (2 ^ (c % p.n.val)))) .Bit (word lanes)
  let m ← (← magnitudes p k false a bits).mapM (kept gates)
  let x ← m.mapM fun b => gates.sum [b, sign[0]!] false
  let y ← adders lanesOf (x ++ [← gates.sum [sign[0]!] true]) pieces (if Pulls p 1 then [] else sign)
  let first ← newLift n lanes
  let rest ← y.2.tail.mapM fun _ => newLift (n - 1) lanes
  (·, ⟨vector pieces, vector y.1⟩) <$> under none y.2 (first :: rest)
/-- Part a by the program that the profile and the request name. -/
def anyPart (a lanes : ℕ) : Builds ((List Lift × ℕ) × batch.levers.Added) :=
  if ¬ Redraws p then (·, ⟨vector [], vector []⟩) <$> part p k o a lanes
  else if Pulls p 2 ∧ ¬ o.short then added p k a lanes else squared p k o a lanes

/-- The nonces of a slot: both parts, three given wires, and the open place u - r. -/
def nonces (count : ℕ) : Builds Nonces := do
  let (first, a₁) ← anyPart p k o 0 (1280 * count)
  let (second, a₂) ← anyPart p k o 1 (1536 * count)
  call fun all => do
    let ring := .Z (word (ringBits p 0))
    let x ← given ring (2816 * count) (max first.2 second.2)
    let key ← given ring 2816 0
    let minus ← given ring (256 * count) 0
    let shown ← opens (star x key minus) all
    pure ⟨.make 2#usize [vector first.1, vector second.1], x, key, minus, shown, .make 2#usize [a₁, a₂]⟩
/-- The digits of E_lo, each with its table and width, under the next lifts. -/
def digits (lanes : ℕ) : List (Table × ℕ) → List Lift → Builds (List Lift × ℕ)
  | (T, w) :: more, lifts => do
    let forms ← digitForms T w (← fair (w + T.bits.val) lanes)
    let these ← under none forms (lifts.take w)
    let rest ← digits lanes more (lifts.drop w)
    pure (these.1 ++ rest.1, max these.2 rest.2)
  | [], lifts => pure (lifts, 0)
/-- The kits of a slot: the lifts of o and of E_lo, whose first bit is fair, the open difference, and the verdict bits. -/
def kits (lanes panel : ℕ) : Builds Kits := do
  let g := Nat.log 2 (cells p)
  let circle ← newLifts 22 22 lanes
  let lifts ← newLifts 22 (22 - g) lanes
  let x ← digits lanes (k.digits.val.zip ((rowOf p).digits.map (·.1))) lifts.tail
  let covered ← call fun _ => given (.Z 22#usize) lanes x.2
  let shown ← call fun _ => opens (linear covered) panel
  let bits ← fair (g + 44) lanes
  let cell ← (circle.drop (22 - g)).mapM fun l => call fun _ => low l.drawn
  let verdicts ← verdicts gates k.top (rowOf p).k₀ cell (bits.take g) (bits.drop g)
  verdicts.forM fun w => call fun _ => output w
  pure ⟨vector circle, vector (lifts.take 1 ++ x.1), covered, shown, vector verdicts, vector []⟩
/-- Slot s lists its nonces and then its kits. The difference opens from all, or from the holders 0 to f on one slot of a key
that is not sealed. -/
def slot (s : ℕ) : Builds (List Nonces × List Kits) := do
  call fun _ => turnTo s
  let a ← (if s < o.attempts.val then ([·]) <$> nonces p k o (tries p o s) else pure [])
  let panel ← call fun all => pure (widened p (if 1 < p.slots.val then all else arc p 0 (p.f.val + 1)))
  let b ← (if s < madeKits p o then ([·]) <$> kits p k (kitsIn p o s) panel else pure [])
  pure (a, b)
/-- In two rounds g₀ Γ - γ opens from the f + 1 holders after the garblers. -/
def gamma (y : ℕ) : Builds (Wire × Public) := call fun _ => do
  let gap ← given .Large 128 0
  (gap, ·) <$> opens (linear gap) (garblers p (o.turn.val + p.f.val + 1) y)
def calls : Builds Layout := do
  let slots ← (List.range p.slots.val).mapM (slot p k o)
  let gammas ← (List.range (ifTwo p o.attempts.val)).mapM (gamma p o)
  pure ⟨vector (slots.flatMap (·.1)), vector (slots.flatMap (·.2)), vector gammas⟩
/-- All holders prepare, the holders 0 to f form the narrow panel, and the check ring has 22 bits if there is a kit. -/
def laidOut (t : seed_engine.keys.Terms) : Result (core.result.Result (Layout × Plan) seed_engine.Abort) := do
  let all := set (everyone p)
  let c ← Program.new t ⟨all, 0#u32, all, set (arc p 0 (p.f.val + 1)), decide (Folds p)⟩
  let c ← Program.check_ring c (word (if 0 < madeKits p o then 22 else ringBits p 0))
  let x ← calls p k o ⟨c, all, false, vector []⟩
  Program.finish x.2.program >>= fun
    | .Ok G => .ok (.Ok (x.1, G))
    | .Err e => .ok (.Err e)

/-- The same under each row on which any T holders sign (section 2 of specs/moulin-on-coverings.md). The program runs on a covering if
the row names one. If the check folds on slots, its panels are arcs from the turn on, and the batch runs in parts. The guards of a sealed
key form the narrow panel. -/
def laidOn (t : seed_engine.keys.Terms) : Result (core.result.Result (Layout × Plan) seed_engine.Abort) := do
  let all := set (everyone p)
  let wide := if Spreads p then arc p o.turn.val (2 * p.f.val + 1) else everyone p
  let narrow := guardsOf p (arc p (if Spreads p then o.turn.val + 2 * p.f.val + 1 else 0) (p.f.val + 1))
  let c ← Program.new t ⟨all, 0#u32, set wide, set narrow, decide (Folds p)⟩
  let c ← (if p.seeds = .All then pure c else seed_engine.program.covering.Program.on_covering c)
  let c ← (if Guarded p then seed_engine.program.sealed.Program.guard c (set narrow) false else pure c)
  let c ← Program.check_ring c (word (if 0 < madeKits p o then 22 else ringBits p 0))
  let c ← (if Spreads p then seed_engine.program.parts.Program.in_parts c else pure c)
  let x ← calls p k o ⟨c, all, false, vector []⟩
  Program.finish x.2.program >>= fun
    | .Ok G => .ok (.Ok (x.1, G))
    | .Err e => .ok (.Err e)

/-- **The layout is this script,** on the written tables k. A set-up that does not fit and a batch that the profile does not admit are
refused. plan gives the plan alone, and the layout has the numbers of slots, lifts and verdict bits that Statement.Batch asks for. -/
def Layouts : Prop := Words64 → ∀ p k t o without, Listed p → tables.constants p.row = .ok k →
  Layout.new p t o without = (if Serves t p ∧ Admits p o then laidOut p k o t else .ok (.Err .Order)) ∧
  batch.plan p t o = (Layout.new p t o without >>= fun | .Ok x => .ok (.Ok x.2) | .Err e => .ok (.Err e)) ∧
  ∀ L G, Layout.new p t o without = .ok (.Ok (L, G)) → Batch.Shaped p o L
/-- **The layout under all options and the further rows with no fixed signers** is the second script, off the robust form. Joined.Accepts says that the engine
takes it under the eleven rows, with signers named where the row asks, and no claim here says so on coverings or in parts. -/
def LayoutsOn : Prop := Words64 → ∀ p k t o without, Loose p → p.firm = false → tables.constants p.row = .ok k →
  Layout.new p t o without = (if Serves t p ∧ Admits p o then laidOn p k o t else .ok (.Err .Order)) ∧
  ∀ L G, Layout.new p t o without = .ok (.Ok (L, G)) → Batch.Shaped p o L

/-- **The coordinator's plan** is that of the layout under these rows too. -/
def PlansOn : Prop := Words64 → ∀ p t o without, Loose p →
  batch.plan p t o = (fun | .Ok x => .Ok x.2 | .Err e => .Err e) <$> Layout.new p t o without

/-- **A profile that is not valid and a row of the robust form are refused** by the layout and by the plan, on all terms and batches. -/
def OffTable : Prop := Words64 → ∀ p t o without, ¬ Tabled p ∨ p.firm = true →
  Layout.new p t o without = .ok (.Err .Order) ∧ batch.plan p t o = .ok (.Err .Order)

end Refine.Frazil.Batch
