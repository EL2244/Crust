import Refine.FrazilLarge.Statement.Commit
import Refine.Frazil.Statement.Tables
import Rust.FrazilLargeRun.Funs.Lib
/-! # A batch: its program and its items

Sections 3 and 7 of specs/frazil-large.md. A program is a script of calls of the engine's builder, and it returns where these calls
return. It also fixes the free nodes that specs/frazil-large.md does not name (parts, joins, sums and constants), and it draws one source for all items of a
kind. The tables are those that frazil writes for row 3. The calls of a run are taken as they return. -/
noncomputable section
namespace Refine.FrazilLarge.Script
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made Items)
open frazil_large.batch (Builder Batch)
open frazil.tables (Table Constants Value)
open large_engine.base (Ring Planes Data)
open large_engine.program (Program Plan Wire Shape To Lifted)
open large_engine.run (Run)
open seed_engine (Abort)
open Refine.Frazil.Tables (Ops Form slice vector close rows «alias» halves Runs)

/-! ## Calls -/
abbrev Calls := StateT Program Result
def long (n : ℕ) : U64 := ⟨.ofNat 64 n⟩
def source (ρ : Ring) (s : Shape) (count : ℕ) : Calls Wire := fun c => Program.source c ρ s (word count)
def given (ρ : Ring) (s : Shape) (count : ℕ) : Calls Wire := fun c => Program.given c ρ s (word count)
def chosen (ρ : Ring) (s : Shape) (count : ℕ) : Calls Wire := fun c => Program.chosen c ρ s (word count) 1#usize
def sum (l : List (Wire × ℕ)) (a : ℕ) : Calls Wire := fun c => Program.sum c (slice (l.map fun x => (x.1, long x.2))) (long a)
def part (w : Wire) (a count : ℕ) : Calls Wire := fun c => Program.part c w (word a) (word count)
def join (l : List Wire) : Calls Wire := fun c => Program.join c (slice l)
def pick (w : Wire) (l : List (ℕ × Bool)) : Calls Wire := fun c => Program.pick c w (vec (l.map fun x => (word x.1, x.2)))
def keep (l : List (Wire × Wire)) (x : Option Wire) : Calls Wire := fun c => Program.keep c ⟨vector l, x, none⟩
def byValues (f : large_engine.program.Form) (t : To) : Calls Wire := fun c => Program.keep_values c f t
def lift (ρ : Ring) (m : ℕ) (f : Option large_engine.program.Form) (count : ℕ) : Calls Lifted := fun c => Program.lift c ρ (word m) f (word count)
/-- ι, and the weight times ϱ - ϱ₁. The builder refuses a weight that is no multiple of 2^(n - m). -/
def weighed (l : Lifted) (w : ℕ) : Calls (Wire × Wire) := fun c => Program.weighed c l (long w)
/-- The forms w, a sum of products, and the star of x on s. -/
def linear (w : Wire) : large_engine.program.Form := ⟨.new _, some w, none⟩
def products (l : List (Wire × Wire)) : large_engine.program.Form := ⟨vec l, none, none⟩
def star (x s : Wire) (period runs : ℕ) : large_engine.program.Form := ⟨.new _, none, some ⟨x, s, word period, word runs⟩⟩
def gates : Ops Calls Wire := ⟨fun l one => sum (l.map (·, 1)) one.toNat, keep⟩
/-- The plan and the outputs of a script, from the program c on. -/
def ends {α : Type} (x : Calls α) (c : Program) : Result (core.result.Result (α × Plan) Abort) := do
  let y ← x c
  Program.finish y.2 >>= fun | .Ok P => .ok (.Ok (y.1, P)) | .Err e => .ok (.Err e)

/-! ## Scripts -/
/-- count vectors of fair bits from one source. -/
def bits (count lanes : ℕ) : Calls (List Wire) := do
  let all ← source .Bit .Lanes (count * lanes)
  (List.range count).mapM fun i => part all (i * lanes) lanes
/-- A lifted source, and lifted forms with a further term, with the weights 2^i from 2^low on. -/
def drawnBit (i lanes : ℕ) : Calls (Wire × Wire × Wire) := do let l ← lift .Wide (64 - i) none lanes; (l.bit, ·) <$> weighed l (2 ^ i)
def raised (ρ : Ring) (low lanes : ℕ) (forms : List (Form Wire)) (further : Option Wire) : Calls (List (Wire × Wire)) :=
  forms.zipIdx.mapM fun x => do
    let y ← close gates x.1 further
    weighed (← lift ρ (bitsOf ρ - (low + x.2)) (some ⟨vec y.1, y.2, none⟩) lanes) (2 ^ (low + x.2))
def bySet (parts : List (Wire × ℕ)) (sets : ℕ) : Calls Wire := do
  join (← (List.range sets).flatMapM fun i => parts.mapM fun x => part x.1 (i * x.2) x.2)
/-- The index bits of a table, and the forms of the digits of the value that it draws. -/
def width (T : Table) : ℕ := Nat.log 2 T.cells.val.length
def digitForms (T : Table) (x : List Wire) : Calls (List (Form Wire)) :=
  «alias» gates T ((List.range (width T)).map fun i v => v < 2 ^ width T ∧ v.testBit i) (x.take (width T)) (x.drop (width T))
section
variable (k : Constants) (p : Profile) (o : Order)
/-- x₁ and 2 x₂, set by set. -/
def nonce (sets fold : ℕ) (short : Bool) : Calls Wire := do
  bySet (← (k.cells.val.zip k.rows.val).zipIdx.mapM fun ((T, R), a) => do
    let (lanes, w) := (places a * sets / fold, width T)
    let fair ← bits (w + T.bits.val) lanes
    let forms ← if short then digitForms T fair else rows gates (nats R.val) (fair.take (w - 1)) (fair.drop (w - 1))
    let sign ← lift .Small (17 - a) none lanes
    let first ← weighed sign (2 ^ 64 - (2 ^ w - 1) * 2 ^ a)
    let rest ← raised .Small a lanes forms (some sign.bit)
    (·, places a / fold) <$> keep (first :: rest) none) sets
/-- Runs of 256 / fold wires, filled up with a zero wire. -/
def filled (x : Wire) (fold : ℕ) : Calls Wire := if fold = 1 then pure x else do
  let zero ← sum [(← part x 0 1, 0)] 0
  pick (← join [x, zero]) ((List.range 2816).map fun i => (if i % 256 < 256 / fold then i / 256 * (256 / fold) + i % 256 else 2816 / fold, false))
def attempts : Calls (List Wire) := do
  let x ← nonce k (setsOf p o) (foldOf p o) o.short
  let s ← given .Small .Equal 2816
  let u ← byValues (star (← filled x (foldOf p o)) s 256 11) .Rows
  let μ ← source .Q (.Low (word (turnsOf p))) (o.count.val * bundles p)
  pure [x, u, μ, ← source .Bit .OneWhole (o.count.val * (p.t.val + 1) * 32)]
/-- One gate for all bundles of all turns. -/
def turns (picks key : Wire) : Calls Wire := do
  keep (← (List.range (turnsOf p)).mapM fun s => do
    pure (← pick picks (List.replicate 1280 (s, false)), ← pick key ((List.range 1280).map fun i =>
      let (τ, a) := (i / bundles p, turnsOf p * (i % bundles p) + s); (if a % 256 < τ then a + 256 - τ else a - τ, a % 256 < τ)))) none
def load : Calls (List Wire) := do
  let ring ← given .Small .OneLanes 704
  let s₁ ← given .Q .OnePlain 1280
  let picks ← given .Q .Lanes (turnsOf p)
  let equal ← byValues (linear ring) .Load
  let key ← byValues (linear s₁) .Load
  pure [← pick equal ((List.range 2816).map fun i => (i % 4 * 704 + i / 4, false)), ← turns p picks key]
/-- The form of ρ, and the top seven bits of o. -/
def number (sets : ℕ) : Calls (large_engine.program.Form × List Wire) := do
  let circle ← (List.range 64).mapM (drawnBit · sets)
  let low ← (List.range' 22 21).mapM (drawnBit · sets)
  let high ← k.digits.val.foldlM (init := (([] : List (Wire × Wire)), 43)) fun x T => do
    let forms ← digitForms T (← bits (width T + T.bits.val) sets)
    (fun y => (x.1 ++ y, x.2 + width T)) <$> raised .Wide x.2 sets forms none
  let less ← (low.map (·.2) ++ high.1).mapM fun x => (x.1, ·) <$> sum [(x.2, 2 ^ 64 - 1)] 0
  pure (products (circle.map (·.2) ++ less), (circle.drop 57).map (·.1))
/-- The star of hot on the vector with 1 up to k₀ and the steps above. -/
def verdicts (cell : List Wire) (sets : ℕ) : Calls large_engine.program.Form := do
  let x ← bits (7 + k.top.bits.val) sets
  let (hot, above) ← halves gates k.top 4 cell (x.take 7) (x.drop 7)
  let zero ← sum [(cell[0]!, 0)] 0
  let one ← sum [(cell[0]!, 0)] 1
  let wire : Value Wire → Wire × ℕ | .Fixed b => (if b then one else zero, 1) | .Bits w => (w, 1)
  let left ← bySet (hot.map wire) sets
  (star left · 128 1) <$> bySet ((List.range 128).map fun i => wire (if i ≤ 4 then .Fixed true else above.getD (127 - i) (.Fixed false))) sets
def kits : Calls (List Wire) := do
  let (form, cell) ← number k (setsOf p o)
  let ρ ← byValues form .Slots
  let b ← byValues (← verdicts k cell (setsOf p o)) .Plain
  pure [ρ, ← source .Wide .OneTrace o.count.val, b]
/-- The outputs and the plan. -/
def layout : Result (core.result.Result (List Wire × Plan) Abort) :=
  if Bounded o ∧ (Loads o → p.absent) then do
    let c ← Program.new p.terms
    let c ← if p.groups ∧ Attempts o then Program.on_groups c else pure c
    let c ← if p.terms.slots.val = 1 then Program.by_values c else pure c
    ends (if o.kits then kits k p o else if Loads o then load p else attempts k p o) c
  else .ok (.Err .Order)
end

/-! ## Points -/
/-- A holder's points of the selectors. -/
def selectors (p : Profile) (rank : ℕ) : Grid :=
  ⟨1, turnsOf p, fun _ s => coord .Q (weightAt ((List.range p.terms.slots.val).map (slotAt .Q)) (pointAt p.terms .Q rank) s) 0⟩
/-- The wires of u: the sum of the parts of an attempt, part k times X^(256 k / fold). -/
def unfolded (g : Grid) (count fold : ℕ) : Grid := ⟨8, 64 * count, fun c i => ∑ k ∈ Finset.range fold, let shift := k * 64 / fold
  (if i % 64 < shift then -1 else 1) * g.val c (64 * (i / 64 * fold + k) + (i % 64 + 64 - shift) % 64)⟩
/-- The run gives the points g on wire number i of w. -/
def Shows (ρ : Ring) (r : Run) (w : List Wire) (i : ℕ) (planes count : ℕ) (g : Grid) : Prop :=
  g.planes = planes ∧ g.count = count ∧ ∃ u ∈ w[i]?, ∃ d, Run.output r u = .ok (.Ok d) ∧ IsData d (some (ρ, g))
/-- The outputs of the run have the sizes of the order, and x holds them. -/
def Gave (B : Batch) (x : Items → Prop) : Prop :=
  let (p, o, r, w) := (B.seat.profile, B.order, B.run, B.wires.val)
  if o.kits then ∃ a b c, Shows .Wide r w 0 8 (p.terms.slots.val * setsOf p o) a ∧ Shows .Wide r w 1 8 o.count.val b ∧
    Shows .Bit r w 2 8 (128 * setsOf p o * valuesOf p) c ∧ x = fun i => ∃ y, i = .Kits y ∧ Holds .Wide y.rho a ∧ Holds .Wide y.cover b ∧ Holds .Bit y.bits c
  else if Loads o then ∃ a b, Shows .Small r w 0 8 2816 a ∧ Shows .Q r w 1 1 1280 b ∧ x = fun i => ∃ y z, i = .Load y z ∧ Holds .Small y a ∧ Holds .Q z b
  else ∃ a b c d, Shows .Small r w 0 8 (setsOf p o * 2816 / foldOf p o) a ∧ Shows .Small r w 1 8 (64 * setsOf p o * valuesOf p) b ∧
    Shows .Q r w 2 1 (o.count.val * bundles p) c ∧ Shows .Bit r w 3 8 (o.count.val * (p.t.val + 1) * 32) d ∧ x = fun i => ∃ y, i = .Nonces y ∧
      y.fold.val = foldOf p o ∧ Holds .Small y.x a ∧ Holds .Small y.u (if foldOf p o = 1 then b else unfolded b o.count.val (foldOf p o)) ∧
      Holds .Q y.mu c ∧ Holds .Bit y.whole d

/-! ## Claims -/
/-- **The parts of programs are these scripts,** on the written tables k, from each program on. -/
def Parts : Prop := Words64 → ∀ k, frazil.tables.constants .Three = .ok k → ∀ (c : Builder) (sets : Usize), sets.val ≤ 2 ^ 10 →
  (∀ (fold : Usize) short, 1 ≤ fold.val → Builder.nonce c sets fold short = nonce k sets.val fold.val short c) ∧
  Runs (Builder.number c sets) (fun x => (x.1, x.2.val)) (number k sets.val c) ∧
  (∀ cell : Slice Wire, cell.val.length = 7 → Builder.verdicts c cell sets = verdicts k cell.val sets.val c) ∧
  ∀ p picks key, Seated p → Builder.turns c p picks key = turns p picks key c
/-- **The layout is this script,** and plan gives its plan. -/
def Layouts : Prop := Words64 → ∀ k, frazil.tables.constants .Three = .ok k → ∀ p o, Seated p →
  (fun | .Ok x => .Ok (x.1.val, x.2) | .Err e => .Err e) <$> batch.layout p o = layout k p o ∧
  batch.plan p o = (fun | .Ok x => .Ok x.2 | .Err e => .Err e) <$> layout k p o

/-- **Points** are those of the output, if it lies in the ring that is asked for. -/
def Reads : Prop := ∀ {Self ty} (H : large_engine.base.Held Self (UScalar ty)) ρ [HeldLaws H ρ] r w x, Run.output r w = .ok x →
  batch.points H r w ⦃ y => match x, y with
    | .Ok d, .Ok y => H.view d = .ok (some y)
    | .Ok d, .Err e => e = .Order ∧ H.view d = .ok none
    | .Err e, .Err e' => e = e'
    | _, _ => False ⦄
/-- **Start, step and made.** A batch of attempts gives the run the wires ring, and a load these wires, the stored form modulo q and the selectors. -/
def Batches : Prop := Words64 →
  (∀ sh k ring salt q (o : Order) (s : Seat) fresh x, FitShare sh → LargeEngine.Fit k → Part sh.group.profile s.profile →
    Holds .Small ring (seen .Small ring) → batch.layout s.profile o = .ok x → let call := Batch.start (sh, k, ring) salt q (o, s) fresh
    match x with
    | .Err e => call = .ok (.Err e)
    | .Ok (w, P) => ∀ y, large_engine.keys.Keys.among k s.profile.terms = .ok y → match y with
      | none => call = .ok (.Err .Order)
      | some k' => ∃ G : alloc.vec.Vec Data, AreData G.val ((if o.kits then [] else [some (.Small, seen .Small ring)]) ++ if Loads o then
          [some (.Q, seen .Q sh.vectors.turns), some (.Q, selectors s.profile k'.me.val)] else []) ∧
        call = (fun | .Ok z => .Ok (⟨z.1, k', s, w, o⟩, z.2) | .Err e => .Err e) <$> Run.start k' P q salt (G, .new _) fresh) ∧
  ∀ B : Batch, (∀ b fresh, Batch.step B b fresh = (fun z => (z.1, { B with run := z.2 })) <$> Run.step B.run B.keys b fresh) ∧
    (∀ e, (∀ w, Run.output B.run w = .ok (.Err e)) → B.wires.val ≠ [] → Seated B.seat.profile → Batch.made B = .ok (.Err e)) ∧
    ∀ key x d, Listed key → Part key B.seat.profile → Bounded B.order → Gave B x → Run.digest B.run = .ok (.Ok d) →
      Batch.made B ⦃ r => ∃ m, r = .Ok m ∧ m.order = B.order ∧ m.seat = B.seat ∧ m.digest = d ∧ x m.items ∧ FitMade key m ⦄

end Refine.FrazilLarge.Script
