import Refine.MoulinBlock.Statement.Sets
import Refine.MoulinBlock.Statement.Maps
import Refine.MoulinUnaided.Statement.Programs
import Block.Joined.Layout.Placing
import Block.Joined.Layout.Outputs
/-! # The layout and the program of a block

The model gives a block a layout and a program (placing and steps of Block.Joined.Layout). Each round opens a list of
forms, which are affine in the slots of ciphertexts and pairs, and the next round reads the values that came back. The claim
says that the code's placement is that layout, and that its stages open the same forms in the same order, refuse the same
replies and keep the same rows, under the public signs of any toss and on any values that the coordinator returns in the right count and below P. -/
noncomputable section
namespace Refine.MoulinBlock
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Refine.MoulinUnaided (Word Words Ranges RowsOf Stores)
open Refine.MoulinUnaided.Wire (Wide calls coinOf)
open _root_.Block.Joined (Tn)
open _root_.Block.Joined.Layout (Kind RowId Lab placing unlisted opened takenBy spotAt)
open _root_.MoulinBlock.Engine (Form Var Cell Rounds Results Setup Signs)

/-! ## Places -/
variable (k : Kind)
/-- The code numbers the slots of all ciphertexts, and then those of all pairs. -/
def place : Var → ℕ
  | .inl x => 16384 * x.1.val + x.2.val
  | .inr x => 16384 * (k.cts + x.1.val) + x.2.val
/-- The slot belongs to the session. -/
def Inside : Var → Prop
  | .inl x => x.1.val < k.cts
  | .inr x => x.1.val < k.pairs.length
/-- The slots of pairs that the engine opens, rising: the squares of the sources of signs. -/
def shownSlots : List (Fin 728 × Cell) :=
  ((List.finRange 728).product (List.finRange 16384)).filter fun x => ∃ s, s.Uses k ∧ (placing k).at k (.sign s) = x
/-- The words l hold f at the places from a up to b. -/
def Spans (l : List U64) (a b : ℕ) (f : Var → Fp) : Prop :=
  l.length = b - a ∧ ∀ v, Inside k v → a ≤ place k v → place k v < b → Word l[place k v - a]! (f v)
/-- The layout has the model's ciphertexts, pairs and opened slots, three tosses, and 349 units of room for values. -/
structure LaidOut (L : layout.Layout) : Prop where
  ciphertexts : L.ciphertexts.val = k.cts
  pairs : L.pairs.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) = k.pairs
  shown : (L.shown.val.flatMap fun r => List.range' r.start.val (r.end.val - r.start.val)) =
    (shownSlots k).map fun x => place k (.inr x)
  tosses : L.tosses.val = 3
  attempts : L.attempts.val = 349
/-- The places of pairs that stay hidden and go to party i of n. -/
def hidden (i n : ℕ) : List ℕ := (List.range' (16384 * k.cts) (16384 * k.pairs.length)).filter fun a =>
  (a / 16384 - k.cts) % n = i ∧ a ∉ (shownSlots k).map fun x => place k (.inr x)
/-- What the engine and the session read of the layout. -/
structure Answers [moulin_unaided.Ext] (L : layout.Layout) : Prop extends LaidOut k L where
  sizes : layout.Layout.impl.ciphertexts L ⦃ n => n.val = k.cts ⦄ ∧ layout.Layout.impl.pairs L ⦃ n => n.val = k.pairs.length ⦄
  fresh : L.fresh ⦃ r => r.start.val = 0 ∧ r.end.val = 16384 * k.cts ⦄
  products : L.products ⦃ r => r.start.val = 16384 * k.cts ∧ r.end.val = 16384 * (k.cts + k.pairs.length) ⦄
  pair : ∀ p : Usize, p.val < k.pairs.length → L.pair p ⦃ a => k.pairs[p.val]? = some (a.val[0]!.val, a.val[1]!.val) ⦄
  count : L.shown_count ⦃ n => n.val = (shownSlots k).length ⦄
  opened : ∀ p : Usize, p.val < k.pairs.length → L.opened_in p ⦃ r =>
    Ranges r.val (((shownSlots k).filter fun x => x.1.val = p.val).map fun x => place k (.inr x)) ⦄
  opens : ∀ (a : Usize) x, Inside k (.inr x) → a.val = place k (.inr x) →
    layout.Layout.impl.shown L a ⦃ b => b = true ↔ x ∈ shownSlots k ⦄
  held : ∀ i n : Usize, 0 < n.val → L.held i n ⦃ r => Ranges r.val (hidden k i n) ∧
      ∀ x ∈ r.val, 16384 * k.cts ≤ x.start.val ∧ x.end.val ≤ 16384 * (k.cts + k.pairs.length) ⦄ ∧
    L.held_count i n ⦃ c => c.val = (hidden k i n).length ⦄

/-! ## Who runs the program -/
/-- A party holds shares σ of all slots, and the least party adds constants. The coordinator holds nothing. -/
inductive Holder | party (σ : Var → Fp) (least : Bool) | coordinator
def Holder.least : Holder → Bool | party _ least => least | coordinator => false
/-- The share of a form, as in the engine's model. -/
def Holder.share : Holder → Form → Fp
  | party σ least, f => f.on σ + if least then f.2 else 0
  | coordinator, _ => 0

variable [X : moulin_unaided.Ext] (h : Holder)
/-- The holder's shares of the ciphertexts' slots, and the program that starts on them. -/
def Starts (fresh : alloc.vec.Vec U64) : Prop := match h with
  | .party σ _ => Spans k fresh.val 0 (16384 * k.cts) σ
  | .coordinator => True
def begin (L : layout.Layout) (fresh : alloc.vec.Vec U64) : Result program.Program := match h with
  | .party _ least => program.Program.new L fresh least
  | .coordinator => program.Program.public L
/-- The holder's shares of the pairs' slots, and the slots that the engine opened, on any values cells. -/
def Products (shares shown : Slice U64) (cells : Fin 728 → Cell → Fp) : Prop :=
  Words shown.val ((shownSlots k).map fun x => cells x.1 x.2) ∧ match h with
    | .party σ _ => Spans k shares.val (16384 * k.cts) (16384 * (k.cts + k.pairs.length)) σ
    | .coordinator => True
/-- The final check's combination of all that was opened, under the weights that any stream f gives: the weight of each
slot, and the weighted sum of the values less the constant part. It reads no share, so it may follow calls that wipe them. -/
def Weighs (p : program.Program) (seen : List (Form × Fp)) : Prop :=
  Wide → ∀ f p', Relation.ReflTransGen (fun a b => program.Program.shed a = ok b) p p' →
    program.Program.weigh p' (moulin_core.hash.opened 136#usize f) ⦃ r =>
      let sum := ∑ i, MoulinUnaided.Wire.filled P seen.length f i • seen[i]
      Spans k r.1.val 0 (16384 * (k.cts + k.pairs.length)) sum.1.1 ∧ Word r.2 (sum.2 - sum.1.2) ⦄
/-- The code follows the rounds F from the state (s, p), where seen lists what has opened so far. A round sends the shares
of its forms and takes in return any values below P, one for each form. At the end the state keeps the outputs. -/
def Follows {G : Setup} (Keeps : program.BlockProgram → program.Program → Results → Prop) :
    Rounds G (Option Results) → List (Form × Fp) → program.BlockProgram → program.Program → Prop
  | .done none, _, s, p => s.stage p ⦃ r => r.1 = .Err .OpenedValue ⦄
  | .done (some o), seen, s, p => s.stage p ⦃ r => r.1 = .Ok false ∧ Keeps r.2.1 r.2.2 o ∧ Weighs k r.2.2 seen ⦄
  | .step _ _ v next, seen, s, p => s.stage p ⦃ r => r.1 = .Ok true ∧
      program.Program.pending r.2.2 ⦃ x => Words x.val (v.map h.share) ⦄ ∧
      ∀ (sums : Slice U64) heard, Words sums.val heard.v → heard.v.length = v.length →
        program.Program.receive r.2.2 sums ⦃ p' => Follows Keeps (next heard) (seen ++ v.zip heard.v) r.2.1 p' ⦄ ⦄

/-! ## What is kept -/
variable (o : Results)
/-- The opened value of each label, and the share of each output. -/
def told : Lab → Fp := opened o.told
def kept : Block.Joined.Layout.Out → Fp := unlisted (o.held.map h.share)
/-- The rows ρ, each of w masks. -/
def rowsOf {n : ℕ} (w : ℕ) (ρ : Fin n → RowId) (hw : ∀ r, w = (ρ r).size := by intro; rfl) : RowsOf n w where
  key r := coords.symm fun l => kept h o (.key (ρ r) l)
  mask r i := kept h o (.mask (ρ r) (i.cast (hw r)))
  tie r i := told o (.tie (.mask (ρ r) (i.cast (hw r))))
  mac r i := coords.symm fun l => kept h o (.prod (ρ r) l (i.cast (hw r)))
/-- The key rows, and the shares of M = (m, m', m''). -/
def LoadedAs (x : moulin_unaided.load.Kept) : Prop := Stores x.rows h.least (rowsOf h o 9 .key) ∧
  Below P x.shares.val fun i : Fin 5895 => match spotAt i with
    | .inl b => kept h o (.mask (.key b.1) (b.2.castLE (show 3 ≤ 9 by decide)))
    | .inr (.inl l) => kept h o (.key .tag l)
    | .inr (.inr b) => kept h o (.mt b)
/-- Attempt a: its number and its rows. -/
def AttemptAs (x : Usize × moulin_unaided.online.AttemptRows) (a : Tn) : Prop := x.1.val = a.val ∧
  Stores x.2.digits h.least (rowsOf h o 3 (.digit a)) ∧ Stores x.2.test h.least (rowsOf h o 3201 fun _ : Fin 1 => .gate a) ∧
  Stores x.2.cells h.least (rowsOf h o 120 fun _ : Fin 1 => .cell a) ∧ Stores x.2.cover h.least (rowsOf h o 1 (.cover a))
/-- The attempts that are not void, rising. -/
def live : List Tn := (List.finRange 238).filter fun a => (takenBy (told o) a).isSome

/-! ## The claims -/
/-- The parameter set is one of the two for blocks, and r has its scales. -/
def RowIs (params : moulin_core.params.Params) (r : Moulin.Proof.Row) : Prop :=
  ∃ size, ParamsAre params size ∧ r.sc1 = size.row.g₁ ∧ r.sc2 = size.row.g₂
/-- What the engine opened, each slot with its value. -/
def first (cells : Fin 728 → Cell → Fp) : List (Form × Fp) :=
  (shownSlots k).map fun x => (_root_.MoulinBlock.Engine.one (.inr x), cells x.1 x.2)
/-- The model's program of a block for the row r, under the public signs in y. It does not read the toss that tests a dealing. -/
abbrev rounds (G : Setup) (r : Moulin.Proof.Row) (cells : Fin 728 → Cell → Fp) (y : Signs) :=
  ((placing .block).layout (G := G) .block r none).run cells 0 y
/-- **The tables and the program of a block**, on a machine with words of 64 bits. -/
def Programs : Prop := Wide → ∀ c, tables.Tables.new suite.Eighteen.Insts.Moulin_blockSuiteSuite c ⦃ t =>
  t.crs = c ∧ Answers .block t.placement.layout ∧ ∀ (G : Setup) params r, RowIs params r →
    ∀ h fresh, Starts .block h fresh → begin h t.placement.layout fresh ⦃ p => p.layout = t.placement.layout ∧
      ∀ shares shown cells, Products .block h shares shown cells → program.Program.take_products p shares shown ⦃ p =>
        ∀ toss, let F := rounds G r cells (signsIn calls (coinOf toss))
        program.BlockProgram.new p t.placement t.mixer toss params ⦃ x => match x.1 with
          | .Err e => e = .OpenedValue ∧ F = .done none
          | .Ok s => F ≠ .done none ∧ Follows .block h (fun s p o => p.layout = t.placement.layout ∧
              s.keep p ⦃ y => LoadedAs h o y.loaded ∧ List.Forall₂ (AttemptAs h o) y.attempts.val (live o) ⦄)
              F (first .block cells) s x.2 ⦄ ⦄ ⦄ ⦄
omit X in
/-- Some replies of the right lengths lead through all rounds to the outputs o. -/
def Leads {G : Setup} : Rounds G (Option Results) → Results → Prop
  | .done x, o => x = some o
  | .step _ _ v next, o => ∃ y, y.v.length = v.length ∧ Leads (next y) o
omit X in
/-- The premises can be met, and under all public signs some replies lead through all rounds to outputs in which each attempt
is live. -/
def ProgramsMet : Prop := (∀ size, ∃ params r, ParamsAre params size ∧ RowIs params r) ∧
  (∀ h cells, (∃ fresh, Starts .block h fresh) ∧ ∃ shares shown, Products .block h shares shown cells) ∧
  ∀ (G : Setup) r y, ∃ o, Leads (rounds G r 1 y) o ∧ (live o).length = 238
end Refine.MoulinBlock
