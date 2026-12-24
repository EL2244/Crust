import Refine.NunatakCores.Statement.Circuit
import Refine.SeedEngine.Statement.Safe
import Refine.SeedEngine.Statement.HonestSealed
import Rust.NunatakCores.Funs.Layout
/-! # The program of a batch

Algorithms 2 and 3 of specs/nunatak-cores.md, with the slots of section 8 and the guards of section 9, as a script of calls on a program of the engine. Side 0 means
nonces and side 1 blocks. Lays lists what a party may rely on in the plan that the script gives. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk OnFields GuardedFields guards GuardedAs StandsBy coefficients operands)
open Refine.SeedEngine.Batch.Build (word vec)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
deriving instance Inhabited for layout.Tags
/-- A number as a word of 32 bits. -/
abbrev word32 := Refine.SeedEngine.Batch.Build.set

/-! ## Orders and sizes -/
/-- For each attempt and part, whether its item is carried. -/
def carries (o : items.Order) : List (List Bool) := o.attempts.val.map fun a => a.val.map (·.isSome)
/-- The side of each part, and whether it is carried. -/
def entries (l : List (List Bool)) : List (ℕ × Bool) := l.flatMap fun a => a.mapIdx fun i b => (min i 1, b)
/-- The count of the new or of the carried items of a side. -/
def tally (o : items.Order) (side : ℕ) (carried : Bool) : ℕ := (entries (carries o)).count (side, carried)
/-- The number of an item among the new or the carried items of its side, and among all carried items. -/
def origin (o : items.Order) (k i : ℕ) : Origin :=
  let before := entries ((carries o).take k ++ [(carries o)[k]!.take i])
  if ((carries o)[k]!)[i]! then .Carried (word (before.count (min i 1, true))) (word (before.countP (·.2)))
  else .New (word (before.count (min i 1, false)))
def origins (o : items.Order) : List (List Origin) := (carries o).mapIdx fun k a => (List.range a.length).map (origin o k)
def attempts (o : items.Order) : ℕ := o.attempts.val.length
/-- The places of an item, its places and groups in slot s, and its digits below the top. -/
def size (p : Profile) (side : ℕ) : ℕ := if side = 0 then 1280 else block p
def placesIn (p : Profile) (side s : ℕ) : ℕ := (inSlot p (size p side) s).length
def groupsIn (p : Profile) (side s : ℕ) : ℕ := (runs p (size p side) s)[0]!.2
def below (p : Profile) (side : ℕ) : ℕ := if side = 0 then p.nonce_digits.val else p.block_digits.val
/-- The lanes of the nonces or the cores of all attempts in slot s. -/
def lanes (p : Profile) (o : items.Order) (side s : ℕ) : ℕ := attempts o * (if side = 0 then 1 else p.stages.val) * placesIn p side s
/-- The vectors that a block keeps. -/
def keeps (p : Profile) : ℕ := 4 + p.middle.val + p.middle.val / 2
/-- The exponent of 2 in a width. -/
def twos (w : ℕ) : ℕ := (List.range 64).findIdx w.testBit
/-- Signer number j, the dealers, dealer number i of slot s, and the set that its sets hold. -/
def signer (r : Roles) (j : ℕ) : ℕ := (listed r.signers.val)[j]!
def dealers (p : Profile) : ℕ := if lines p = 1 then p.f.val else (chain p).D
def dealer (p : Profile) (r : Roles) (s i : ℕ) : ℕ := (nats r.order.val)[firstDealer p s + i]!
def within (p : Profile) (r : Roles) (s i : ℕ) : ℕ :=
  if lines p = 1 then (List.range i).foldl (fun U k => U ||| 2 ^ dealer p r s k) 0 else 0
/-- The family of summand i. -/
def family (p : Profile) (r : Roles) (s i : ℕ) : Family :=
  if i < dealers p then .Known (word (dealer p r s i)) (word32 (within p r s i)) else .One (word32 (within p r s i))
def own (j : ℕ) : Family := .Known (word j) 0#u32
/-- The round of the sum place of the exact form. -/
def sumRound (p : Profile) : ℕ := if 0 < jointBits p 1 1 then 2 else 1

/-! ## What a plan holds -/
section
variable (P : Plan)
/-- w is a wire of this ring and count, which stands after this round and is known to this set. -/
def Wired (w : Wire) (ring : Ring) (count ready known : ℕ) : Prop :=
  IsWire P w.val ring count ∧ (node P w.val).ready.val = ready ∧ (node P w.val).known.val = known
def knowers : Family → ℕ
  | .All => 0
  | .Known j _ => 2 ^ j.val
  | .One U => 2 ^ P.terms.n.val - 1 - U.val
def Source (w : Wire) (ring : Ring) (count : ℕ) (f : Family) : Prop := Wired P w ring count 0 (knowers P f) ∧
  ∃ G a, (node P w.val).op = .Drawn G a ∧ G.val < P.regions.val.length ∧ (region P G.val).stream = .Source ∧ (region P G.val).family = f
def Input (w : Wire) (owner count : ℕ) : Prop := Wired P w .Bit count 1 (2 ^ owner) ∧ (node P w.val).op = .Shown
def Given (w : Wire) (ring : Ring) (count ready known : ℕ) : Prop := Wired P w ring count ready known ∧ (node P w.val).op = .Given
/-- The last round of a place. -/
def latest : ℕ := (P.steps.val.map (·.round.val)).foldr max 0
def Output (w : Wire) (count : ℕ) : Prop :=
  IsWire P w.val .Bit count ∧ (node P w.val).output = true ∧ (node P w.val).ready.val ≤ latest P
/-- x is a place of this kind, ring and count, with these senders and this round. -/
def Placed (x : Place) (kind : Kind) (ring : Ring) (count senders round : ℕ) : Prop :=
  let s := step P x.val
  x.val < P.steps.val.length ∧ s.kind = kind ∧ s.ring = ring ∧ s.count.val = count ∧ s.senders.val = senders ∧ s.round.val = round
/-- u is the reply to a place. -/
def Replies (u : Public) (ring : Ring) (count : ℕ) (x : ℕ) : Prop :=
  IsShown P u.val ring count ∧ (shown P u.val).given = false ∧ x < P.steps.val.length ∧ (shown P u.val).ready = (step P x).round
def Disclosed (u : Public) (ring : Ring) (count : ℕ) : Prop :=
  ∃ x, Replies P u ring count x ∧ (step P x).kind = .Open ∧ (step P x).public = some u

/-- The wires of count new items of a side in slot s. -/
structure Makes (p : Profile) (r : Roles) (side s count : ℕ) (x : Fresh) : Prop where
  sizes : x.places.val = placesIn p side s ∧ x.groups.val = groupsIn p side s ∧ x.digits.val = below p side ∧ x.top.val = 3 + side
  xi : x.xi.val.length = (chain p).D ∧
    ∀ i (h : i < x.xi.val.length), Source P x.xi.val[i] .Residue (count * groupsIn p side s) (family p r s i)
  inputs : x.inputs.val.length = dealers p ∧ ∀ i (h : i < x.inputs.val.length), x.inputs.val[i].val.length = 25 + side ∧
    ∀ w ∈ x.inputs.val[i].val, Input P w (dealer p r s i) (count * groupsIn p side s)
  set : x.set.val.length = (if lines p = 1 then below p side + (3 + side) else 0) ∧ ∀ w ∈ x.set.val,
    let U := word32 (within p r s (dealers p))
    Wired P w .Bit (count * groupsIn p side s) 0 (knowers P (.One U)) ∧ (node P w.val).op = .OfSet U
  kept : x.kept.val.length = (if side = 0 then 3 * T p else keeps p) ∧ ∀ w ∈ x.kept.val, Output P w (count * placesIn p side s)
  dithers : side = 0 → ∀ i (h : i < x.kept.val.length), Wired P x.kept.val[i] .Bit (count * placesIn p side s) 0 (2 ^ signer r (i / 3)) ∧
    ∃ l, (node P x.kept.val[i].val).op = .Concat l ∧ ∀ y ∈ l.val, Source P y.1 .Bit (count * groupsIn p side s) (own (signer r (i / 3)))
  g : x.g.val.length = (if side = 0 then 3 else 0) ∧ ∀ u ∈ x.g.val, Disclosed P u .Bit (count * placesIn p side s)
/-- The wires of a piece of a mask. -/
structure Pieced (owner width count : ℕ) (x : Piece) : Prop where
  odd : x.odd.val = width / 2 ^ twos width
  random : x.random.val.length = twos width ∧ ∀ w ∈ x.random.val, Source P w .Bit count (own owner)
  inputs : x.inputs.val.length = Nat.clog 2 x.odd.val ∧ ∀ w ∈ x.inputs.val, Input P w owner count
/-- The wires of slot s up to the difference. -/
structure Lower (p : Profile) (o : items.Order) (r : Roles) (s : ℕ) (l : Slot) : Prop where
  runs : l.runs.val.map pairs = [runs p 1280 s, runs p (block p) s] ∧ nats l.counts.val = [placesIn p 0 s, placesIn p 1 s]
  nonces : (l.nonces.isSome ↔ 0 < tally o 0 false) ∧ ∀ x ∈ l.nonces, Makes P p r 0 s (tally o 0 false) x
  blocks : (l.blocks.isSome ↔ 0 < tally o 1 false) ∧ ∀ x ∈ l.blocks, Makes P p r 1 s (tally o 1 false) x
  carried : ∃ a b, lists l.carried.val = [a, b] ∧ a.length = (if 0 < tally o 0 true ∧ p.form = .Exact then 3 * T p else 0) ∧
    (∀ i (h : i < a.length), Given P a[i] .Bit (tally o 0 true * placesIn p 0 s) 0 (2 ^ signer r (i / 3))) ∧
    b.length = (if 0 < tally o 1 true then keeps p else 0) ∧ ∀ w ∈ b, Given P w .Bit (tally o 1 true * placesIn p 1 s) 0 0
  dithers : l.dithers.val.length = 4 * T p ∧
    ∀ i (h : i < l.dithers.val.length), Source P l.dithers.val[i] .Bit (lanes p o 1 s) (own (signer r (i / 4)))
  masks : (l.masks.isSome ↔ p.form = .Exact) ∧ ∀ m ∈ l.masks, m.pieces.val.length = T p ∧
    (∀ j (h : j < m.pieces.val.length), Pieced P (signer r j) (width p 0) (lanes p o 0 s) m.pieces.val[j].1 ∧
      Pieced P (signer r j) (width p 2) (lanes p o 1 s) m.pieces.val[j].2) ∧
    (m.joint.isSome ↔ 0 < jointBits p 1 1) ∧ ∀ x ∈ m.joint, let bits := jointBits p (lanes p o 0 s) (lanes p o 1 s) + 8
      Source P x.1 .Residue bits .All ∧ Disclosed P x.2 .Residue bits ∧ (shown P x.2.val).ready.val = 1
/-- The wires of slot s after the difference. The bits of J' stand after round known, and W stands before round last. -/
structure Upper (p : Profile) (o : items.Order) (known last s : ℕ) (l : Slot) : Prop where
  ties : (l.ties.isSome ↔ p.form = .Exact) ∧ ∀ t ∈ l.ties, Given P t.side .Residue (lanes p o 1 s) (sumRound p) 0 ∧
    t.tie.val < P.ties.val.length ∧ sides P t.tie.val = [t.side.val] ∧
    ∃ k, t.factors = .Given k ∧ (nats P.factors.val)[k.val]? = some (lanes p o 0 s)
  j : l.j.val.length = p.middle.val ∧
    ∀ u ∈ l.j.val, IsShown P u.val .Bit (lanes p o 1 s) ∧ (shown P u.val).given = true ∧ (shown P u.val).ready.val = known
  w : l.w.val.length = 4 ∧ ∀ w ∈ l.w.val, Output P w (lanes p o 1 s) ∧ (node P w.val).ready.val < last
/-- A loose place toward a target, and its mask. -/
def Loose (x : Place × Wire) (ring : Ring) (count target panel round : ℕ) : Prop :=
  Placed P x.1 (.Loose (word target)) ring count panel round ∧ (step P x.1.val).mask = some x.2 ∧ IsWire P x.2.val ring count

variable (L : Layout)
/-- The last round that opens a digit of g, the round of the difference, the round after which J' stands, and the round of the tags. -/
def openedAt : ℕ := ((L.slots.val.flatMap fun l => l.nonces.toList.flatMap (·.g.val)).map fun u => (shown P u.val).ready.val).foldr max 0
def sumsAt : ℕ := (step P L.difference.1.val).round.val
def knownAt : ℕ := max (openedAt P L) (sumsAt P L)
def tagsAt : ℕ := (step P (L.tags.val[0]!).bits.1.val).round.val
end
/-- The cut of the coarse form. -/
def cutOf (p : Profile) : seed_engine.program.Cut :=
  ⟨1536#usize, p.cell_bits, word (p.middle.val + 4), word32 (2 ^ (p.cell_bits.val - 5) + T p / 2)⟩
/-- A set of holders as a number. -/
def setOf' (s : Finset ℕ) : ℕ := ∑ j ∈ s, 2 ^ j
/-- The panel of the tags of signer number v. -/
def tagPanel (p : Profile) (r : Roles) (v : ℕ) : ℕ := setOf' (panel r.signers.val r.preparers.val (2 * p.f.val + 1) v)
/-- The profile, the terms, the sets and the lengths of the order are admitted. -/
def Accepts (p : Profile) (terms : seed_engine.keys.Terms) (preparers : U32) (o : items.Order) : Prop :=
  Row p ∧ Serves terms p ∧ 0 < attempts o ∧ Admitted p o.signers.val preparers.val ∧ ∀ a ∈ o.attempts.val, a.val.length = 1 + p.stages.val
/-- The layout L names these wires, public vectors and places of the plan P. -/
structure Lays (p : Profile) (o : items.Order) (preparers : U32) (L : Layout) (P : Plan) : Prop where
  accepts : Accepts p P.terms preparers o ∧ attempts o ≤ 64 ∧ P.parties.preparers = preparers ∧ P.parties.outsiders = 0#u32
  roles : IsRoles p L.roles ∧ L.roles.signers = o.signers ∧ L.roles.preparers = preparers
  «from» : lists L.from.val = origins o
  slots : L.slots.val.length = p.slots.val ∧ ∀ s (h : s < L.slots.val.length),
    Lower P p o L.roles s L.slots.val[s] ∧ Upper P p o (knownAt P L) (tagsAt P L) s L.slots.val[s]
  difference : Placed P L.difference.1 (if p.form = .Exact then .Sum else .Cut (cutOf p)) .Residue (attempts o * 1536) o.signers.val
      (if p.form = .Exact then sumRound p else openedAt P L + 1) ∧
    Replies P L.difference.2 .Residue (attempts o * 1536) L.difference.1.val ∧ (step P L.difference.1.val).public = some L.difference.2
  voids : (L.voids.isSome ↔ p.form = .Coarse) ∧ (step P L.difference.1.val).voids = L.voids ∧
    ∀ u ∈ L.voids, Replies P u .Bit (attempts o * T p) L.difference.1.val
  tags : L.tags.val.length = T p ∧ ∀ v (h : v < L.tags.val.length),
    Loose P L.tags.val[v].residues .F (attempts o) (signer L.roles v) (tagPanel p L.roles v) (tagsAt P L) ∧
    Loose P L.tags.val[v].bits .K (attempts o) (signer L.roles v) (tagPanel p L.roles v) (tagsAt P L)
  /-- What a party reads at the end outlasts the check. -/
  own : (∀ l ∈ L.slots.val, ∀ w ∈ l.w.val ++ (l.nonces.toList ++ l.blocks.toList).flatMap (·.kept.val), w.val < P.own_wires.val) ∧
    ∀ t ∈ L.tags.val, t.residues.2.val < P.own_wires.val ∧ t.bits.2.val < P.own_wires.val
  /-- J' stands before the tags, no reply uses up what a party reads at the end, given bits, the bits of sets and low bits stand from the start,
  the bits of J' are the only public coefficients, and no sum reads what a reply uses up. -/
  flow : knownAt P L < tagsAt P L ∧
    (∀ l ∈ L.slots.val, ∀ w ∈ l.w.val ++ (l.nonces.toList ++ l.blocks.toList).flatMap (·.kept.val), StandsBy P w.val (node P w.val).ready.val) ∧
    ∀ w < P.own_wires.val, ((node P w).op = .Given → (node P w).ring = .Bit → (node P w).ready.val = 0) ∧
      ((∀ U, (node P w).op = .OfSet U → (node P w).ready.val = 0) ∧ ∀ a, (node P w).op = .Low a → (node P w).ready.val = 0) ∧
      (∀ u ∈ coefficients (node P w).op, ∃ l ∈ L.slots.val, u ∈ nats l.j.val) ∧
      ∀ a ∈ operands (node P w).op, StandsBy P a (node P a).ready.val

/-! ## The script -/
abbrev Build := Script circuit.Builder
abbrev gates := circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic
namespace Build
def call {α : Type} (f : Program → Result (α × Program)) : Build α := fun c => do
  let (a, x) ← f c.program; .ok (a, { c with program := x })
def act (f : Program → Result Program) : Build Unit := fun c => do let x ← f c.program; .ok ((), { c with program := x })
def look (f : Program → Result Usize) : Build ℕ := fun c => do let a ← f c.program; .ok (a.val, c)
/-- The round after r. Rounds stay under 2^32. -/
def after (r : ℕ) : Build ℕ := fun c => if r < 2 ^ 32 then .ok (r + 1, c) else .fail .panic
def times {α : Type} (n : ℕ) (x : Build α) : Build (List α) := (List.range n).mapM fun _ => x
def turn (s : ℕ) : Build Unit := act (Program.turn_to · (word s))
def source (f : Family) (ring : Ring) (count : ℕ) : Build Wire := call (Program.source · f ring (word count))
def input (owner count : ℕ) : Build Wire := call (Program.input · (word owner) .Bit (word count) 1#usize)
def given (ring : Ring) (count ready known : ℕ) : Build Wire := call (Program.given · ring (word count) (word ready) (word32 known))
def concat (parts : List (Wire × ℕ × ℕ)) : Build Wire :=
  call (Program.concat · (vec (parts.map fun x => (x.1, word x.2.1, word x.2.2))).slice)
def numbers (owner : ℕ) (bits : List (Wire × ℕ)) (f : Factors) : Build Unit :=
  act (Program.numbers · (word owner) (vec (bits.map fun x => (x.1, word32 x.2))).slice f)
def «open» (f : Form) (panel : ℕ) : Build Public := call (Program.open · f (word32 panel) 0#usize)
def product (a b : Wire) (linear : Option Wire) : Form := ⟨vec [(a, b)], linear, none⟩
def xor := Gate.xor gates

/-- Step 2 of Algorithm 2 for one dealer: its inputs B₀, …, B₂₂, a₁, …, and its word. -/
def dealt (owner : ℕ) (xi : Wire) (b top : ℕ) : Build (List Wire × List Wire) := do
  let inputs ← times (22 + top) (input owner (← look (Program.count · xi)))
  let a₀ ← xor (← item inputs 10) (← item inputs 0)
  let _ ← (List.range' 1 (top - 1)).foldlM (init := none) fun (before : Option Wire) e => do
    let o ← xor (← item inputs (22 + e)) (← xor (← item inputs (10 + e)) (← item inputs e))
    let left ← Gate.not gates (← item inputs (9 + e))
    let right ← item inputs (e - 1)
    let form ← match before with
      | none => pure (product left right (some o))
      | some x => do pure (product (← xor left x) (← xor right x) (some (← xor o x)))
    act (Program.claim · form)
    pure (some o)
  numbers owner (inputs.zip (List.ofFn SeedEngine.gammaWeight)) (.Direct (← call (Program.tie · xi)) 1#u32)
  pure (inputs, (inputs.take 23).drop (23 - b) ++ [a₀] ++ inputs.drop 23)
/-- One vector by place, from the vectors of the lines. -/
def byPlace (count : ℕ) (runs : List (ℕ × ℕ)) (l : List Wire) : Build Wire :=
  concat ((List.range count).flatMap fun x => List.zipWith (fun w a => (w, x * runs[0]!.2, a.2)) l runs)
/-- **Algorithm 2** in slot s. -/
def fresh (p : Profile) (r : Roles) (count side s : ℕ) : Build Fresh := do
  let (n, b, top, places) := (count * groupsIn p side s, below p side, 3 + side, byPlace count (runs p (size p side) s))
  let xi ← (List.range (chain p).D).mapM fun i => source (family p r s i) .Residue n
  let dealt ← (xi.take (dealers p)).zipIdx.mapM fun x => dealt (dealer p r s x.2) x.1 b top
  let set ← times (if lines p = 1 then b + top else 0) (call (Program.of_set · (word32 (within p r s (dealers p))) (word n) 0#usize))
  let tops := List.range (if side = 0 then 3 else 0)
  let u ← (listed r.signers.val).mapM fun j => times (lines p) (times tops.length (source (own j) .Bit n))
  let sums ← Gate.lines gates (chain p) (dealt.map (·.2) ++ if lines p = 1 then [set] else [])
    ((List.range (lines p)).map fun line => tops.map fun e => u.map fun x => (x[line]!)[e]!)
  let low := if side = 0 then b else b - p.middle.val
  let digits ← (List.range' low (b + top - low)).mapM fun d => do places (← sums.mapM (item · d))
  let (kept, g) ← if side = 0 then do
      let panel (e : ℕ) := if p.slots.val = 1 then setOf' (narrow r.signers.val r.preparers.val e) else r.preparers.val
      let g ← tops.mapM fun e => do «open» ⟨vec [], some (← item digits e), none⟩ (panel e)
      pure (← (u.flatMap fun x => tops.map fun e => x.map (·[e]!)).mapM places, g)
    else do
      let pairs ← (List.range (p.middle.val / 2)).mapM fun i => do Gate.keep gates [(← item digits (2 * i), ← item digits (2 * i + 1))] none
      pure (digits.drop p.middle.val ++ digits.take p.middle.val ++ pairs, [])
  kept.forM fun w => act (Program.output · w)
  pure ⟨word (placesIn p side s), word (groupsIn p side s), word b, word top, vec xi, vec (dealt.map (vec ·.1)), vec set, vec kept, vec g⟩

/-- A piece on 2^a W₁ values: a sources and ⌈log₂ W₁⌉ inputs. -/
def piece (owner width count : ℕ) : Build Piece := do
  let random ← times (twos width) (source (own owner) .Bit count)
  let odd := width / 2 ^ twos width
  pure ⟨vec random, vec (← times (Nat.clog 2 odd) (input owner count)), word32 odd⟩
/-- Its wires with their weights, times a factor. -/
def weighed (x : Piece) (a : ℕ) : List (Wire × ℕ) :=
  (x.inputs.val.mapIdx fun i w => (w, a * if i + 1 < x.inputs.val.length then 2 ^ i else x.odd.val - 2 ^ i)) ++
    x.random.val.mapIdx fun i w => (w, a * (x.odd.val * 2 ^ i))
/-- Steps 2 and 3 of Algorithm 3 in one slot, on n₀ lanes of nonces and n₁ of cores. -/
def masks (p : Profile) (r : Roles) (n₀ n₁ : ℕ) : Build (Masks × List Wire) := do
  let all ← (listed r.signers.val).mapM fun j => do
    pure ((← piece j (width p 0) n₀, ← piece j (width p 2) n₁), ← times 4 (source (own j) .Bit n₁))
  let bits := jointBits p n₀ n₁
  let joint ← if bits = 0 then pure none else do
    let (a, here) ← if p.slots.val = 1 then (fun a => (a, a)) <$> source .All .Residue (bits + 8) else call (Program.paired · (word (bits + 8)))
    pure (some (a, ← «open» (product here here none) (← get).wide.val))
  pure (⟨vec (all.map (·.1)), joint⟩, all.flatMap (·.2))
/-- The carried wires of slot s, and steps 2 and 3 or the u'. -/
def lower (p : Profile) (o : items.Order) (r : Roles) (s : ℕ) (nonces blocks : Option Fresh) : Build Slot := do
  let first ← (List.range (if 0 < tally o 0 true ∧ p.form = .Exact then 3 * T p else 0)).mapM fun i =>
    given .Bit (tally o 0 true * placesIn p 0 s) 0 (2 ^ signer r (i / 3))
  let second ← times (if 0 < tally o 1 true then keeps p else 0) (given .Bit (tally o 1 true * placesIn p 1 s) 0 0)
  let (masks, dithers) ← if p.form = .Exact then Prod.map some id <$> masks p r (lanes p o 0 s) (lanes p o 1 s)
    else (none, ·) <$> (List.range (4 * T p)).mapM fun i => source (own (signer r (i / 4))) .Bit (lanes p o 1 s)
  let runs (side : ℕ) := vec ((runs p (size p side) s).map fun x => (word x.1, word x.2))
  pure ⟨.make 2#usize [runs 0, runs 1], .make 2#usize [word (placesIn p 0 s), word (placesIn p 1 s)], nonces, blocks,
    .make 2#usize [vec first, vec second], vec dithers, masks, none, vec [], vec []⟩
/-- Kept vector number i of a side, for all attempts. -/
def ofAttempts (o : items.Order) (l : Slot) (side i : ℕ) : Build Wire := do
  let n := (nats l.counts.val)[side]!
  concat (← ((origins o).flatMap fun a => if side = 0 then a.take 1 else a.drop 1).mapM fun
    | .New x => do pure (← item ((if side = 0 then l.nonces else l.blocks).elim [] (·.kept.val)) i, x.val * n, n)
    | .Carried x _ => do pure (← item (lists l.carried.val)[side]! i, x.val * n, n))
/-- The ties of step 4 in slot s. -/
def ties (p : Profile) (o : items.Order) (r : Roles) (s : ℕ) (l : Slot) (m : Masks) : Build Ties := do
  let side ← given .Residue (← look (Program.count · (← item l.dithers.val 0))) (sumRound p) 0
  let tie ← call (Program.tie · side)
  let factors ← call (Program.factors · (word (lanes p o 0 s)) 0#usize)
  (listed r.signers.val).zipIdx.forM fun j => do
    let u ← (List.range 3).mapM fun e => do pure (← ofAttempts o l 0 (3 * j.2 + e), 2 ^ e)
    let u' ← (List.range 4).mapM fun e => do pure (← item l.dithers.val (4 * j.2 + e), 2 ^ e)
    let x ← item m.pieces.val j.2
    numbers j.1 (u ++ weighed x.1 8) factors
    numbers j.1 (u' ++ weighed x.2 16) (.Direct tie 7856641#u32)
  pure ⟨side, tie, factors⟩
/-- The ties, and steps 6 and 7 in slot s. It gives the round after W stands. -/
def upper (p : Profile) (o : items.Order) (r : Roles) (known s : ℕ) (l : Slot) : Build (Slot × ℕ) := do
  let ties ← l.masks.mapM (ties p o r s l)
  let n ← look (Program.count · (← item l.dithers.val 0))
  let j ← times p.middle.val (call (Program.given_public · (word n) (word known)))
  let core ← (List.range (keeps p)).mapM (ofAttempts o l 1)
  let carry ← Gate.carry gates ((core.drop 4).take p.middle.val) (core.drop (4 + p.middle.val)) j
  let columns ← (List.range 4).mapM fun e => do
    pure ((← item core e) :: (← (List.range (T p)).mapM fun i => item l.dithers.val (4 * i + e)) ++ if e = 0 then [carry] else [])
  let w ← Gate.add gates columns
  let ready ← (List.range 4).mapM fun e => do
    let x ← item w e
    act (Program.output · x)
    after (← Gate.ready gates x)
  pure ({ l with ties, j := vec j, w := vec w }, ready.foldr max 0)
/-- **Algorithm 3.** -/
def batch (p : Profile) (o : items.Order) (r : Roles) : Build Layout := do
  let slots := List.range p.slots.val
  let made (side : ℕ) := slots.mapM fun s =>
    if 0 < tally o side false then do turn s; some <$> fresh p r (tally o side false) side s else pure none
  let nonces ← made 0
  let blocks ← made 1
  let low ← slots.mapM fun s => do
    turn s
    let l ← lower p o r s nonces[s]! blocks[s]!
    pure (l, ← (l.nonces.elim [] (·.g.val)).mapM fun u => look (Program.ready_public · u))
  let opened := (low.flatMap (·.2)).foldr max 0
  let (difference, voids) ← if p.form = .Exact then (·, none) <$> call (Program.sum · r.signers (word (attempts o * 1536)) (word (sumRound p)))
    else do
      let round ← after opened
      (fun x => ((x.1, x.2.1), some x.2.2)) <$> call (Program.cut · r.signers (word (attempts o * 1536)) (cutOf p) (word round))
  let known := max opened (← look (Program.ready_public · difference.2))
  let least ← after known
  let high ← low.zipIdx.mapM fun x => do turn x.2; upper p o r known x.2 x.1.1
  let last := (high.map (·.2)).foldr max least
  turn 0
  let tags ← (listed r.signers.val).zipIdx.mapM fun v => do
    let loose (ring : Ring) := call (Program.loose · ring (word (attempts o)) (word v.1) (word32 (tagPanel p r v.2)) (word last))
    pure (⟨← loose .F, ← loose .K⟩ : layout.Tags)
  pure ⟨r, vec ((origins o).map vec), vec (high.map (·.1)), difference, voids, vec tags⟩
end Build

/-- The layout and the plan of an order, or the refusal of the engine. All preparers form the wide panel. In the sealed form the signers
are the narrow panel and the guards. -/
def program (p : Profile) (terms : seed_engine.keys.Terms) (preparers : U32) (o : items.Order) :
    Result (core.result.Result (Layout × Plan) seed_engine.Abort) := do
  let (S, A) := (o.signers.val, preparers.val)
  let few := setOf' (if p.slots.val = 1 then narrow S A p.f.val else panel S A (p.f.val + 1) 0)
  let start ← Program.new terms ⟨preparers, 0#u32, preparers, if p.sealed then o.signers else word32 few, p.slots.val = 1⟩
  let start ← if p.sealed then seed_engine.program.sealed.Program.guard start o.signers false else pure start
  let (L, c) ← Build.batch p o ⟨o.signers, preparers, vec ((order S A).map word)⟩ ⟨start, preparers⟩
  let plan ← Program.finish c.program
  match plan with
  | .Ok P => .ok (.Ok (L, P))
  | .Err e => .ok (.Err e)

/-- **new returns on all profiles, terms, sets and orders** of at most 64 attempts. It refuses what is not admitted, and else gives what
the script gives. A plan that it gives keeps the rules of the engine, and the layout names its parts. It lies on fields but for its
guards, a plain plan has none, those of a sealed plan are the signers, and each plan takes the keys of its form. -/
def LaysOut : Prop := Words64 → ∀ p terms preparers o, attempts o ≤ 64 → layout.Layout.new p terms preparers o ⦃ r =>
  if Accepts p terms preparers o then program p terms preparers o = .ok r ∧ match r with
    | .Ok x => x.2.terms = terms ∧ Lays p o preparers x.1 x.2 ∧ RunOk x.2 ∧ FlowOk x.2 ∧ (if p.sealed then GuardedFields x.2 else OnFields x.2) ∧
        guards x.2 = (if p.sealed then o.signers.val else 0) ∧ ∀ k : seed_engine.keys.Keys, p.sealed = k.«seal».isSome → GuardedAs x.2 k
    | .Err e => e = .Order
  else r = .Err .Order ⦄

end Refine.NunatakCores
