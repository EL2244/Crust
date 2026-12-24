import Refine.MoulinUnaided.Statement.Rows
import Refine.MoulinUnaided.Statement.Forms
import MoulinUnaided.Layout.Placing
import MoulinUnaided.Layout.Outputs
/-! # The programs before the final check

The model gives each kind of session a layout and a program (placing and steps). The program goes round by round. Each
round opens a list of forms, which are affine in the slots of ciphertexts and pairs, and the next round reads the values
that came back. The claims say that the code's placement is that layout, and that its stages open the same forms in the
same order, refuse the same replies and keep the same rows, on any values that the coordinator returns in the right count and below P. The test on
dealt shares after the first round belongs to the session, so the model's program is taken without it. Key sets 1 to 3
stay outside. -/
noncomputable section
namespace Refine.MoulinUnaided
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open _root_.MoulinUnaided.Layout (Kind RowId Lab placing unlisted takenBy spotAt)
open _root_.Moulin.Engine (Form Var Cell Rounds Results)
open _root_.Moulin.Engine (Setup)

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
def shownSlots : List (Fin 192 × Cell) :=
  ((List.finRange 192).product (List.finRange 16384)).filter fun x => ∃ s, s.Uses k ∧ (placing k).at k (.sign s) = x
/-- The words l hold f at the places from a up to b. -/
def Spans (l : List U64) (a b : ℕ) (f : Var → Fp) : Prop :=
  l.length = b - a ∧ ∀ v, Inside k v → a ≤ place k v → place k v < b → Word l[place k v - a]! (f v)
/-- The layout has the model's ciphertexts, pairs and opened slots. -/
structure LaidOut (L : layout.Layout) : Prop where
  ciphertexts : L.ciphertexts.val = k.cts
  pairs : L.pairs.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) = k.pairs
  shown : (L.shown.val.flatMap fun r => List.range' r.start.val (r.end.val - r.start.val)) =
    (shownSlots k).map fun x => place k (.inr x)
  tosses : L.tosses.val = if k = .keygen then 4 else 3
  attempts : L.attempts.val = 4 * k.blocks

/-- The places that ranges hold. -/
def Ranges (l : List (core.ops.range.Range Usize)) (places : List ℕ) : Prop :=
  (∀ r ∈ l, r.start.val ≤ r.end.val) ∧ (l.flatMap fun r => List.range' r.start.val (r.end.val - r.start.val)) = places
/-- The places of pairs that stay hidden and go to party i of n. -/
def hidden (i n : ℕ) : List ℕ := (List.range' (16384 * k.cts) (16384 * k.pairs.length)).filter fun a =>
  (a / 16384 - k.cts) % n = i ∧ a ∉ (shownSlots k).map fun x => place k (.inr x)
/-- What the engine and the sessions read of the layout. -/
structure Answers [Ext] (L : layout.Layout) : Prop extends LaidOut k L where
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
/-- The words l hold the values x. -/
def Words (l : List U64) (x : List Fp) : Prop := nats l = x.map (·.val)

variable [X : Ext] (h : Holder)
/-- The holder's shares of the ciphertexts' slots, and the program that starts on them. -/
def Starts (fresh : alloc.vec.Vec U64) : Prop := match h with
  | .party σ _ => Spans k fresh.val 0 (16384 * k.cts) σ
  | .coordinator => True
def begin (L : layout.Layout) (fresh : alloc.vec.Vec U64) : Result program.Program := match h with
  | .party _ least => program.Program.new L fresh least
  | .coordinator => program.Program.public L
/-- The holder's shares of the pairs' slots, and the slots that the engine opened, on any values cells. -/
def Products (shares opened : Slice U64) (cells : Fin 192 → Cell → Fp) : Prop :=
  Words opened.val ((shownSlots k).map fun x => cells x.1 x.2) ∧ match h with
    | .party σ _ => Spans k shares.val (16384 * k.cts) (16384 * (k.cts + k.pairs.length)) σ
    | .coordinator => True
/-- The final check's combination of all that was opened, under the weights that any stream f gives: the weight of each slot, and the weighted
sum of the values less the constant part. It reads no share, so it may follow calls that wipe them. -/
def Weighs (p : program.Program) (seen : List (Form × Fp)) : Prop :=
  Wire.Wide → ∀ f p', Relation.ReflTransGen (fun a b => program.Program.shed a = ok b) p p' →
    program.Program.weigh p' (moulin_core.hash.opened 136#usize f) ⦃ r =>
      let sum := ∑ i, Wire.filled P seen.length f i • seen[i]
      Spans k r.1.val 0 (16384 * (k.cts + k.pairs.length)) sum.1.1 ∧ Word r.2 (sum.2 - sum.1.2) ⦄

/-- The code follows the rounds F from the state (s, p), where seen lists what has opened so far, round by round. A round sends the
shares of its forms and takes in return any values below P, one for each form. A refusal has the kind that why gives. At the end the state keeps
the outputs. -/
def Follows {G : Setup} {T : Type} (stage : T → program.Program → Result (core.result.Result Bool error.Abort × T × program.Program))
    (why : List (List (Form × Fp)) → error.Abort) (Keeps : T → program.Program → Results → Prop) :
    Rounds G (Option Results) → List (List (Form × Fp)) → T → program.Program → Prop
  | .done none, seen, s, p => stage s p ⦃ r => r.1 = .Err (why seen) ⦄
  | .done (some o), seen, s, p => stage s p ⦃ r => r.1 = .Ok false ∧ Keeps r.2.1 r.2.2 o ∧ Weighs k r.2.2 seen.flatten ⦄
  | .step _ _ v next, seen, s, p => stage s p ⦃ r => r.1 = .Ok true ∧
      program.Program.pending r.2.2 ⦃ x => Words x.val (v.map h.share) ⦄ ∧
      ∀ (sums : Slice U64) heard, Words sums.val heard.v → heard.v.length = v.length →
        program.Program.receive r.2.2 sums ⦃ p' => Follows stage why Keeps (next heard) (seen ++ [v.zip heard.v]) r.2.1 p' ⦄ ⦄

/-! ## What is kept -/
variable (o : Results)
/-- The opened value of each label, and the share of each output. -/
def told : Lab → Fp := unlisted o.told
def kept : MoulinUnaided.Layout.Out → Fp := unlisted (o.held.map h.share)
/-- The rows ρ, each of w masks. -/
def rowsOf {n : ℕ} (w : ℕ) (ρ : Fin n → RowId) (hw : ∀ r, w = (ρ r).size := by intro; rfl) : RowsOf n w where
  key r := coords.symm fun l => kept h o (.key (ρ r) l)
  mask r i := kept h o (.mask (ρ r) (i.cast (hw r)))
  tie r i := told o (.tie (.mask (ρ r) (i.cast (hw r))))
  mac r i := coords.symm fun l => kept h o (.prod (ρ r) l (i.cast (hw r)))
/-- The key rows, and the shares of M = (m, m', m''). -/
def LoadedAs (x : load.Kept) : Prop := Stores x.rows h.least (rowsOf h o 9 .key) ∧
  Below P x.shares.val fun i : Fin 5895 => match spotAt i with
    | .inl b => kept h o (.mask (.key b.1) (b.2.castLE (show 3 ≤ 9 by decide)))
    | .inr (.inl l) => kept h o (.key .tag l)
    | .inr (.inr b) => kept h o (.mt b)
/-- Attempt a of a batch: its number and its rows. -/
def AttemptAs (x : Usize × online.AttemptRows) (a : Fin 8 × Fin 4) : Prop := x.1.val = 4 * a.1.val + a.2.val ∧
  Stores x.2.digits h.least (rowsOf h o 3 (.digit a)) ∧ Stores x.2.test h.least (rowsOf h o 3201 fun _ : Fin 1 => .gate a) ∧
  Stores x.2.cells h.least (rowsOf h o 120 fun _ : Fin 1 => .cell a) ∧ Stores x.2.cover h.least (rowsOf h o 1 (.cover a))
/-- The shares of the values that a key session deals, in the order of dealing. -/
def Dealt (x : List U64) : Prop :=
  Below P x fun i : Fin (5895 + 6) => h.share (Moulin.Engine.one (.inl ((placing k).spot
    (k.base ((finSumFinEquiv.symm i).map spotAt id)))))

/-! ## The claims -/
/-- The parameter set is for keys of FIPS 204, and r is its row in the model. -/
def RowIs (params : moulin_core.params.Params) (r : Moulin.Proof.Row) : Prop := ∃ size, ParamsAre params size ∧
  r.sc1 = size.row.g₁ ∧ r.sc2 = size.row.g₂ ∧ r.cap0 = 181888 ∧ r.cap1 = 3184000000
/-- Streams 1 to 6 of toss 4 give the weights of the test on dealt shares, each if its words suffice. -/
def Streams (toss : toss.Coin) (o : Fin 6 → Option (Fin 5895 → Fp)) : Prop := ∀ l : Fin 6, ∀ i : Usize, i.val = l + 1 →
  toss.stream i 0#usize ⦃ s => ∃ f, Yields s f ∧ Wire.draw P 5895 f = o l ⦄
def Tossed (toss : toss.Coin) (g : Moulin.Engine.Coin) : Prop := Streams toss fun l => some (g l)
def Short (toss : toss.Coin) : Prop := ∃ o, Streams toss o ∧ ∃ l, o l = none
/-- The weights, or a refusal. -/
def DealingWeights : Prop := ∀ toss,
  (∀ g, Tossed toss g → keygen.program.dealing_weights toss ⦃ r => ∃ w, r = .Ok w ∧
    List.Forall₂ (fun x y => Below P x.val y) w.val (List.ofFn g) ⦄) ∧
  (Short toss → keygen.program.dealing_weights toss = ok (.Err .Draw))
/-- What the engine opened, each slot with its value. -/
def first (cells : Fin 192 → Cell → Fp) : List (Form × Fp) :=
  (shownSlots k).map fun x => (Moulin.Engine.one (.inr x), cells x.1 x.2)
/-- The model's program for the kind k and the row r. -/
abbrev rounds (G : Setup) (r : Moulin.Proof.Row) := ((placing k).layout (G := G) k r none).run

/-- The same rounds, where the first also lists the receivers' values and a test follows it. -/
def tested {G : Setup} (ok : Moulin.Engine.Heard G → Prop) : Rounds G (Option Results) → Rounds G (Option Results)
  | .step toss _ v next => .step toss true v fun h => if ok h then next h else .done none
  | F => F
/-- The model's program of a key session is these rounds with the test on dealt shares, which reads the first six
values that come back. -/
def WithTest : Prop := ∀ (G : Setup) (k : Kind) r ρ cells g, k.Deals →
  ((placing k).layout (G := G) k r (some ρ)).run cells g =
    tested (fun h => Moulin.Engine.OnePolynomial ρ (fun l => h.v.getD l 0) h.y) (rounds k G r cells g)

/-- A batch of nb blocks. -/
def Batch : Prop := ∀ (G : Setup) nb (n : Usize) params r, 1 ≤ nb → nb ≤ 8 → n.val = 4 * nb → RowIs params r →
  placement.Placement.batch n ⦃ pl => Answers (.batch nb) pl.layout ∧
    ∀ h fresh, Starts (.batch nb) h fresh → begin h pl.layout fresh ⦃ p => p.layout = pl.layout ∧
      ∀ shares opened cells g, Products (.batch nb) h shares opened cells → program.Program.take_products p shares opened ⦃ p => batch.program.BatchProgram.new p pl params ⦃ x =>
        match x.1 with
        | .Err e => e = .OpenedValue ∧ rounds (.batch nb) G r cells g = .done none
        | .Ok s => rounds (.batch nb) G r cells g ≠ .done none ∧ Follows (.batch nb) h batch.program.BatchProgram.stage (fun _ => .OpenedValue)
            (fun s p o => p.layout = pl.layout ∧ batch.program.BatchProgram.keep s p ⦃ y => LoadedAs h o y.loaded ∧
              List.Forall₂ (AttemptAs h o) y.attempts.val (((List.finRange 8).product (List.finRange 4)).filter fun a =>
                a.1.val < nb ∧ (takenBy (told o) a).isSome) ⦄)
            (rounds (.batch nb) G r cells g) [first (.batch nb) cells] s x.2 ⦄ ⦄ ⦄ ⦄

/-- The shares of two vectors in turn, as a key session reads them for its dealing. -/
def sharesOf (p : program.Program) (a b : program.Wires) : Result (alloc.vec.Vec U64 × program.Program) := do
  let (ws, p) ← program.Program.concat p (Array.make 2#usize [a, b]).to_slice
  let x ← program.Program.shares_of p ws
  ok (x, p)
/-- A party reads the shares that it deals before the engine's products come, and the coordinator does not. So Q holds
with and without this reading. -/
def MayDeal (deal : program.Program → Result (alloc.vec.Vec U64 × program.Program)) (p : program.Program)
    (Q : program.Program → Prop) : Prop := Q p ∧ deal p ⦃ y => Dealt k h y.1.val ∧ y.2.layout = p.layout ∧ Q y.2 ⦄
/-- The program's seventh round in key generation, round 10 of the session, opens six bits. If all are bits, a
refusal is for want of candidates. -/
def keygenAbort (seen : List (List (Form × Fp))) : error.Abort :=
  if seen.length = 1 + 7 ∧ ∀ x ∈ seen.getLastD [], x.2 = 0 ∨ x.2 = 1 then .FewCandidates else .OpenedValue

/-- Key generation. -/
def Keygen : Prop := ∀ (G : Setup) params r, RowIs params r →
  placement.Placement.keygen .Fips204 ⦃ pl => Answers .keygen pl.layout ∧
    ∀ h fresh, Starts .keygen h fresh → begin h pl.layout fresh ⦃ p => p.layout = pl.layout ∧
      MayDeal .keygen h (fun p => do
          let (a, p) ← placement.Placement.dealt_masks pl p
          let (b, p) ← placement.Placement.sum_masks pl p
          sharesOf p a b) p fun p => ∀ shares opened cells, Products .keygen h shares opened cells →
        program.Program.take_products p shares opened ⦃ p => keygen.program.KeygenProgram.new p pl params ⦃ x =>
          match x.1 with
          | .Err e => e = .OpenedValue ∧ ∀ g, rounds .keygen G r cells g = .done none
          | .Ok s => (∀ g, rounds .keygen G r cells g ≠ .done none) ∧ ∀ toss,
            (Short toss → keygen.program.KeygenProgram.stage s x.2 toss ⦃ y => y.1 = .Err .Draw ⦄) ∧
            ∀ g, Tossed toss g → Follows .keygen h (fun s p => keygen.program.KeygenProgram.stage s p toss) keygenAbort
              (fun s p o => p.layout = pl.layout ∧ keygen.program.KeygenProgram.keep s p ⦃ y =>
                Stores y.conversion h.least (rowsOf h o 1283 .tie) ∧ Stores y.seed h.least (rowsOf h o 3 .omega) ∧
                Stores y.test_bits h.least (rowsOf h o 2 fun _ : Fin 1 => .bits) ∧
                Stores y.t h.least (rowsOf h o 8 fun i : Fin (256 * 2) => .tz (i.divNat, i.modNat)) ∧
                Below P y.shift.val fun i => told o (.Δ (spotAt i)) ⦄)
              (rounds .keygen G r cells g) [first .keygen cells] s x.2 ⦄ ⦄ ⦄ ⦄

/-- Resharing, at the old signers and the coordinator. -/
def Reshare : Prop := ∀ (G : Setup) r,
  placement.Placement.reshare ⦃ pl => Answers .reshare pl.layout ∧
    ∀ h fresh, Starts .reshare h fresh → begin h pl.layout fresh ⦃ p =>
      reshare.program.ReshareProgram.new p pl ⦃ x => x.2.layout = pl.layout ∧
        MayDeal .reshare h (fun p => do
            let (a, p) ← reshare.program.ReshareProgram.dealt x.1 p
            let (b, p) ← placement.Placement.sum_masks pl p
            sharesOf p a b) x.2 fun p => ∀ shares opened cells, Products .reshare h shares opened cells →
          program.Program.take_products p shares opened ⦃ p => ∀ toss,
            (Short toss → reshare.program.ReshareProgram.stage x.1 p toss ⦃ y => y.1 = .Err .Draw ⦄) ∧ ∀ g, Tossed toss g →
            Follows .reshare h (fun s p => reshare.program.ReshareProgram.stage s p toss) (fun _ => .OpenedValue)
              (fun s p o => p.layout = pl.layout ∧ reshare.program.ReshareProgram.keep s p ⦃ y =>
                Stores y.conversion h.least (rowsOf h o 1283 .tie) ∧ Stores y.seed h.least (rowsOf h o 3 .omega) ∧
                LoadedAs h o y.loaded ⦄)
              (rounds .reshare G r cells g) [first .reshare cells] x.1 p ⦄ ⦄ ⦄ ⦄

/-! ## The premises cover all cases and can be met -/
/-- Each toss gives its weights or runs short. -/
def Tosses : Prop := ∀ toss, (∃ g, Tossed toss g) ∨ Short toss
/-- Some replies of the right lengths lead through all rounds to outputs. -/
def Ends {G : Setup} : Rounds G (Option Results) → Prop
  | .done o => o.isSome
  | .step _ _ v next => ∃ h, h.v.length = v.length ∧ Ends (next h)
omit X in
def Met : Prop := (∀ size, ∃ params r, ParamsAre params size ∧ RowIs params r) ∧
  (∀ k : Kind, k.Valid → ∀ h cells, (∃ fresh, Starts k h fresh) ∧ ∃ shares opened, Products k h shares opened cells) ∧
  (∃ X : Ext, ∀ toss, Tossed toss 0) ∧ ∀ (G : Setup) (k : Kind) r g, Ends (rounds k G r 1 g)
end Refine.MoulinUnaided
