import Refine.GlazeLasting.Statement.SetupTransfers
import Refine.GlazeLasting.Statement.SetupHonest
/-! # The transfers of a set-up at 220 transfers for trees (section 5 of specs/glaze-lasting-samples.md, with section 5.1 of specs/glaze-lasting.md)

The code is the file of glaze-lasting. This is the text of Refine.GlazeLasting with 220 for 341, so a column has 75 bytes in run 1 and 48 in run 2. -/
noncomputable section
namespace Refine.GlazeSamples.Transfers
open Aeneas Aeneas.Std Aeneas.Std.WP Classical Rust Finset glaze_lasting
open Common (Bytes)
open Mldsa (read)
open Glaze (F Words64 cshake stream strs)
open GlazeJoined (zeros cut)
open MoulinUnaided.Wire (Holding packMod unpack)
open GlazeLasting (DrawsIs IsPrefix need outcome prefixOf turbo)
open GlazeLasting.Trees (Grown IsNames)
open GlazeLasting.Setup (Agree Bits ColumnsAre Grows Picked PickedIs bit bitsOf bytesOf due flowBits times)

/-- The bytes of a turn of section 5.1 from the grower, or from the holder, at 220 transfers for trees. -/
def turnBytes (turn : ℕ) (grower : Prop) : ℕ :=
  if grower ↔ turn % 2 = 1 then [1188, 17280 + 1950, 32, 560, 17280 + 1248, 32, 560].getD turn 0 else 0
/-! ## Runs -/
structure Run where
  psid : Bytes
  (chooser holder number : ℕ)
/-- The choices u_0 and the columns V, where column 8 τ + e is V_(τ,e). -/
structure Chooser where
  run : Run
  choices : Bits
  columns : ℕ → Bits
/-- The digits, the columns W and the seed. -/
structure Holder where
  run : Run
  digits : List ℕ
  columns : ℕ → Bits
  seed : Bytes
namespace Run
variable (ρ : Run)
/-- The bytes of a column. -/
def size : ℕ := if ρ.number = 1 then 75 else 48
def way : Bytes := le 1 ρ.chooser ++ le 1 ρ.holder ++ le 1 ρ.number
def names : GlazeLasting.Trees.Names := GlazeLasting.Trees.names ρ.psid ρ.chooser ρ.holder ρ.number
def label (l : String) : Bytes := prefixOf l [ρ.psid, ρ.way]
/-- G_(τ,x). -/
def G (τ x : ℕ) (leaf : Bytes) : Bits := let w := τ + 2 ^ 16 * x
  flowBits (turbo (ρ.label "glaze-lasting/run-bits") w (read (turbo (ρ.label "glaze-lasting/run-leaf") w leaf) 0 32))
/-- The sum of G over the leaves whose place has bit e set, or over all for e = 8. Leaf x stands at the place x XOR Δ. -/
def spread (τ : ℕ) (leaves : Bytes) (Δ e : ℕ) : Bits :=
  ∑ y ∈ range 256 with e = 8 ∨ y.testBit e, ρ.G τ (y ^^^ Δ) ((leaves.drop (32 * y)).take 32)
/-- chi_ν: 20 bytes of the stream before the masks, and x^e at place s for mask 8 s + e. -/
def chi (seed : Bytes) (ν : ℕ) : Bits := let n := 8 * ρ.size - 160
  if ν < n then bitsOf (read (stream cshake "glaze-lasting/run-weights" [ρ.psid ++ ρ.way, seed]) (20 * ν) 20) else Pi.single (ν - n) 1
/-- The sum over the rows of the byte of tree τ times chi. -/
def weighed (columns : ℕ → Bits) (seed : Bytes) (τ : ℕ) : Bits := ∑ ν ∈ range (8 * ρ.size), times (fun e => columns (8 * τ + e) ν) (ρ.chi seed ν)
/-- out(ν, y), for the 27 bytes with the bits y. -/
def out (ν : ℕ) (y : Bits) : Bytes := read (turbo (ρ.label "glaze-lasting/run-out") ν (bytesOf 27 y ++ zeros 5)) 0 32
variable (O : Grown)
/-- Step 1: the messages of the trees and the corrections. -/
def grow (roots strings : Bytes) : Chooser × Bytes :=
  let sum τ := ρ.spread τ (O.leaves ρ.names 8 τ (cut 32 27 roots)[τ]!) 0
  (⟨ρ, sum 0 8, fun c => sum (c / 8) (c % 8)⟩, O.grow ρ.names 8 (cut 32 27 roots) ((cut 64 216 strings).map (cut 32 2)) ++
    (List.range' 1 26).flatMap fun τ => bytesOf ρ.size (sum τ 8 + sum 0 8))
/-- Step 2. -/
def hold (y : Bytes) (p : Picked) (seed : Bytes) : Except error.Abort Holder := do
  let m := y.take 17280; let s := cut 32 216 p.strings; let Δ := O.digits 8 p.choices
  need (O.Passes ρ.names 8 m p.choices s) .Transfer
  let correction τ := if τ = 0 then 0 else bitsOf ((y.drop (17280 + (τ - 1) * ρ.size)).take ρ.size)
  pure ⟨ρ, Δ, fun c => let τ := c / 8
    ρ.spread τ (O.turned ρ.names 8 τ Δ (O.paths ρ.names 8 m p.choices s)) Δ[τ]! (c % 8) + bit Δ[τ]! (c % 8) • correction τ, seed⟩
end Run
/-- Steps 3 and 5: the first n transfers, and the answer. -/
def Chooser.answer (c : Chooser) (seed : Bytes) (n : ℕ) : Picked × Bytes :=
  (⟨(List.range n).map fun ν => .ofNat 256 (c.choices ν).val, (List.range n).flatMap fun ν => c.run.out ν (c.columns · ν)⟩,
    bytesOf 20 (∑ ν ∈ range (8 * c.run.size), c.choices ν • c.run.chi seed ν) ++ (List.range 27).flatMap fun τ => bytesOf 20 (c.run.weighed c.columns seed τ))
/-- Steps 4 and 5: the check, and both strings of the first n transfers. -/
def Holder.test (h : Holder) (y : Bytes) (n : ℕ) : Except error.Abort Bytes := do
  let part k := bitsOf ((y.drop (20 * k)).take 20)
  need (∀ τ < 27, h.run.weighed h.columns h.seed τ = part (τ + 1) + times (bit h.digits[τ]!) (part 0)) .Transfer
  pure <| (List.range n).flatMap fun ν => h.run.out ν (h.columns · ν) ++ h.run.out ν fun c => h.columns c ν + bit h.digits[c / 8]! (c % 8)

/-! ## One end of a pair -/
/-- The next turn is none after a refusal. handed holds K and D at the grower, and z and a at the holder. -/
structure End where
  psid : Bytes
  (own partner : ℕ)
  next : Option ℕ
  handed : Option (List F × List F)
  (under receiving : Option Picked)
  chooser : Option Chooser
  holder : Option Holder
  sending : Option Bytes
namespace End
def start (sid : Bytes) (own partner : ℕ) (wide other : List F) : End :=
  ⟨GlazeLasting.Setup.psid sid own partner, own, partner, some 0, some (wide, other), none, none, none, none, none⟩
variable (O : Grown) (key : Bytes) (p : End)
def draw (l : String) (n : ℕ) : Bytes := read (GlazeLasting.Draws.stream key l p.partner) 0 n
/-- str(t, x). -/
def str (t : ℕ) (x : ℕ → F) : Bytes :=
  read (turbo (prefixOf "glaze-lasting/base" [p.psid]) t (((List.range 5).flatMap fun i => le 6 (x i).val) ++ zeros 2)) 0 32
def grow (number : ℕ) (strings : Bytes) : Bytes × End :=
  let x := Run.grow ⟨p.psid, p.own, p.partner, number⟩ O (p.draw key "run-root" 864) strings; (x.2, { p with chooser := some x.1 })
/-- The step of a turn at the end that sends in it, on the bytes y of the turn before. -/
def step (turn : ℕ) (y : Bytes) : Except error.Abort (Bytes × End) :=
  if turn = 0 then do
    let (z, a) ← due p.handed
    need (z.length = 1080 ∧ a.length = 216) .State
    let b t := (bitsOf (p.draw key "base-bit" 27) t).val
    let x : Picked := ⟨(List.range 216).map fun t => .ofNat 256 (b t), (List.range 216).flatMap fun t => p.str t fun i => z[5 * t + i]!⟩
    pure (packMod ((List.range 216).map fun t => (b t : F) - a[t]!), { p with handed := none, under := some x })
  else if turn = 1 then do
    let (K, D) ← due p.handed
    need (K.length = 1080 ∧ D.length = 270) .State
    let d := unpack 44 216 y
    need (∀ x ∈ d, x < Moulin.P) .Form
    let x t i := K[5 * t + i]! - (d[t]! : F) * D[5 * (t / 4) + i]!
    pure (grow O key { p with handed := none } 1 ((List.range 216).flatMap fun t => p.str t (x t) ++ p.str t fun i => x t i + D[5 * (t / 4) + i]!))
  else if turn = 2 ∨ turn = 5 then do
    let seed := p.draw key "run-seed" 32
    let h ← Run.hold ⟨p.psid, p.partner, p.own, 1 + turn / 4⟩ O y (← due p.under) seed
    pure (seed, { p with under := none, holder := some h })
  else if turn = 3 then do
    let (x, out) := (← due p.chooser).answer y 436
    let p := { p with chooser := none, receiving := some ⟨x.choices.take 220, x.strings.take (32 * 220)⟩ }
    pure (out, { p with under := some ⟨x.choices.drop 220, x.strings.drop (32 * 220)⟩ })
  else if turn = 4 then do
    let s ← (← due p.holder).test y 436
    pure (grow O key { p with holder := none, sending := some (s.take (64 * 220)) } 2 (s.drop (64 * 220)))
  else if turn = 6 then do
    let (x, out) := (← due p.chooser).answer y 220
    pure (out, { p with chooser := none, receiving := some x })
  else do pure ([], { p with holder := none, sending := some (← (← due p.holder).test y 220) })
/-- A turn comes once and in order, on bytes of its length. A refusal ends the pair: it holds no value and takes no further turn. -/
def turn (turn : ℕ) (y : Bytes) : Except error.Abort Bytes × End :=
  let grower := Grows p.own p.partner
  match (do
    need (p.next = some turn ∧ turn < 8) .State
    need (y.length = if turn = 0 then 0 else turnBytes (turn - 1) (¬ grower)) .Form
    let p := { p with next := some (turn + 1) }
    if grower ↔ turn % 2 = 1 then p.step O key turn y else pure ([], p) : Except error.Abort _) with
  | .ok (out, p) => (.ok out, p)
  | .error e => (.error e, ⟨p.psid, p.own, p.partner, none, none, none, none, none, none, none⟩)
end End

/-! ## Rust's values as those of the text -/
structure RunIs (r : setup.transfers.Run) (ρ : Run) : Prop where
  (trees : IsNames r.trees ρ.names) (leaf : IsPrefix r.leaf (ρ.label "glaze-lasting/run-leaf")) (bits : IsPrefix r.bits (ρ.label "glaze-lasting/run-bits"))
  (out : IsPrefix r.out (ρ.label "glaze-lasting/run-out")) (fields : bytes r.fields.val = ρ.psid ++ ρ.way ∧ r.fields.val.length = 67) (size : r.size.val = ρ.size)
def ChooserIs (c : setup.transfers.Chooser) (C : Chooser) : Prop :=
  RunIs c.run C.run ∧ bytes c.choices.val = bytesOf C.run.size C.choices ∧ ColumnsAre c.columns.val C.run.size C.columns
def HolderIs (h : setup.transfers.Holder) (H : Holder) : Prop := RunIs h.run H.run ∧ nats h.digits.val = H.digits ∧ H.digits.length = 27 ∧
  (∀ x ∈ H.digits, x < 256) ∧ ColumnsAre h.columns.val H.run.size H.columns ∧ bytes h.seed.val = H.seed ∧ H.seed.length = 32
/-- The grower chooses in run 1 and holds in run 2. -/
structure EndIs (p : setup.transfers.Pair) (e : End) : Prop where
  names : bytes p.«name».val = e.psid ∧ p.own.val = e.own ∧ p.partner.val = e.partner ∧ (p.grower ↔ Grows e.own e.partner) ∧ p.count.val = 220
  next : p.next.val = e.next.getD Usize.max
  handed : Option.Rel (fun h x => Holding h.wide.val x.1 ∧ Holding h.other.val x.2) p.handed e.handed
  (under : Option.Rel (PickedIs 216) p.under e.under) (receiving : Option.Rel (PickedIs 220) p.receiving e.receiving)
  chooser : Option.Rel (fun c C => ChooserIs c C ∧ C.run.number = if p.grower then 1 else 2) p.chooser e.chooser
  holder : Option.Rel (fun h H => HolderIs h H ∧ H.run.number = if p.grower then 2 else 1) p.holder e.holder
  sending : Option.Rel (fun s y => bytes s.val = y ∧ y.length = 64 * 220) p.sending e.sending

/-- **Transfers.** A turn takes any bytes, and its reply has the length of the turn. -/
class Laws [Ext] (O : outParam Grown) : Prop where
  grows : ∀ a b, setup.transfers.grows a b ⦃ g => g ↔ Grows a.val b.val ⦄
  size : ∀ (turn : Usize) g (count : Usize), count.val = 220 → setup.transfers.bytes turn g count ⦃ r => r.val = turnBytes turn.val g ⦄
  twins : ∀ (s : Slice U8) (n : Usize), 64 * n.val ≤ s.length →
    setup.transfers.twins s n ⦃ r => r.val.val.map (strs ·.val) = (cut 64 n.val (bytes s.val)).map (cut 32 2) ⦄
  new : ∀ sid (own partner : Usize) (h : setup.transfers.Handed) (count : Usize) {wide other}, Holding h.wide.val wide → Holding h.other.val other →
    count.val = 220 → setup.transfers.Pair.new sid own partner h count ⦃ p => EndIs p (.start (bytes sid.val) own.val partner.val wide other) ⦄
  turn : ∀ {p e d key} (turn : Usize) (y : Slice U8), EndIs p e → DrawsIs d key → p.turn turn d y ⦃ r => let x := e.turn O key turn.val (bytes y.val)
    outcome (bytes ·.val) r.1 = x.1 ∧ EndIs r.2 x.2 ∧ ∀ out, x.1 = .ok out → out.length = turnBytes turn.val (Grows e.own e.partner) ⦄
  sending : ∀ {p e}, EndIs p e → setup.transfers.Pair.impl.sending p ⦃ r =>
    Option.Rel (fun s y => bytes s.val = y ∧ y.length = 64 * 220) r.1 e.sending ∧ EndIs r.2 { e with sending := none } ⦄
  receiving : ∀ {p e}, EndIs p e → setup.transfers.Pair.impl.receiving p ⦃ r =>
    Option.Rel (PickedIs 220) r.1 e.receiving ∧ EndIs r.2 { e with receiving := none } ⦄

/-- **Transfers are those of the text**, on the laws of sponges, draws, names and trees. -/
def Claim : Prop := ∀ [Ext], Words64 → ∀ O [GlazeLasting.Sponges.Laws] [GlazeLasting.Streams.Laws] [GlazeLasting.Trees.Laws] [GlazeLasting.Trees.Grows O], Laws O

/-- Both ends take the eight turns, under their keys of draws. Each reads what the other sent in the turn before. -/
def exchange (k k' : Bytes) (p p' : End) : Except error.Abort (End × End) :=
  (fun x => (x.1, x.2.1)) <$> (List.range 8).foldlM (fun (x : End × End × Bytes × Bytes) t => do
    let a := x.1.turn GlazeLasting.Trees.grown k t x.2.2.2; let b := x.2.1.turn GlazeLasting.Trees.grown k' t x.2.2.1
    pure (a.2, b.2, ← a.1, ← b.1)) (p, p', [], [])
/-- **An honest pair passes.** On handed values with z = K + a D, grower and holder pass all turns, and the 220 transfers agree in each direction. -/
def Honest : Prop := ∀ sid i j k k' (K D z a : List F), Grows i j → ¬ Grows j i → K.length = 1080 → D.length = 270 → z.length = 1080 → a.length = 216 →
  (∀ t < 216, ∀ c < 5, z[5 * t + c]! = K[5 * t + c]! + a[t]! * D[5 * (t / 4) + c]!) →
  ∃ g h, exchange k k' (.start sid i j K D) (.start sid j i z a) = .ok (g, h) ∧
    (∃ s ∈ g.sending, ∃ x ∈ h.receiving, Agree 220 s x) ∧ ∃ s ∈ h.sending, ∃ x ∈ g.receiving, Agree 220 s x

end Refine.GlazeSamples.Transfers
