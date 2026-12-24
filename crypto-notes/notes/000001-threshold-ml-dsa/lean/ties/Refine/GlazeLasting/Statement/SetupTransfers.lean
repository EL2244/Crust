import Refine.GlazeLasting.Statement.SetupRuns
import Rust.GlazeLastingTransfers.Funs
/-! # The calls on links and transfers compute the text -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Common (Bytes)
open Glaze (F Words64 strs)
open GlazeJoined (cut)
open MoulinUnaided.Wire (Holding)
open Trees (Grown IsNames)

/-! ## Rust's values as those of the text -/
structure RunIs (r : setup.transfers.Run) (ρ : Run) : Prop where
  (trees : IsNames r.trees ρ.names) (leaf : IsPrefix r.leaf (ρ.label "glaze-lasting/run-leaf")) (bits : IsPrefix r.bits (ρ.label "glaze-lasting/run-bits"))
  (out : IsPrefix r.out (ρ.label "glaze-lasting/run-out")) (fields : bytes r.fields.val = ρ.psid ++ ρ.way ∧ r.fields.val.length = 67) (size : r.size.val = ρ.size)
/-- The bytes hold 216 columns of n bytes. -/
def ColumnsAre (x : List U8) (n : ℕ) (columns : ℕ → Bits) : Prop := bytes x = (List.range 216).flatMap fun c => bytesOf n (columns c)
def ChooserIs (c : setup.transfers.Chooser) (C : Chooser) : Prop :=
  RunIs c.run C.run ∧ bytes c.choices.val = bytesOf C.run.size C.choices ∧ ColumnsAre c.columns.val C.run.size C.columns
def HolderIs (h : setup.transfers.Holder) (H : Holder) : Prop := RunIs h.run H.run ∧ nats h.digits.val = H.digits ∧ H.digits.length = 27 ∧
  (∀ x ∈ H.digits, x < 256) ∧ ColumnsAre h.columns.val H.run.size H.columns ∧ bytes h.seed.val = H.seed ∧ H.seed.length = 32
/-- n transfers at their receiver. -/
def PickedIs (n : ℕ) (x : alloc.vec.Vec U8 × alloc.vec.Vec U8) (y : Picked) : Prop :=
  bytes x.1.val = y.choices ∧ bytes x.2.val = y.strings ∧ y.choices.length = n ∧ y.strings.length = 32 * n
/-- The grower chooses in run 1 and holds in run 2. -/
structure EndIs (p : setup.transfers.Pair) (e : End) : Prop where
  names : bytes p.«name».val = e.psid ∧ p.own.val = e.own ∧ p.partner.val = e.partner ∧ (p.grower ↔ Grows e.own e.partner) ∧ p.count.val = 341
  next : p.next.val = e.next.getD Usize.max
  handed : Option.Rel (fun h x => Holding h.wide.val x.1 ∧ Holding h.other.val x.2) p.handed e.handed
  (under : Option.Rel (PickedIs 216) p.under e.under) (receiving : Option.Rel (PickedIs 341) p.receiving e.receiving)
  chooser : Option.Rel (fun c C => ChooserIs c C ∧ C.run.number = if p.grower then 1 else 2) p.chooser e.chooser
  holder : Option.Rel (fun h H => HolderIs h H ∧ H.run.number = if p.grower then 2 else 1) p.holder e.holder
  sending : Option.Rel (fun s y => bytes s.val = y ∧ y.length = 64 * 341) p.sending e.sending

/-- **Links**, on any bytes under 2^40. -/
class Links.Laws [Ext] : Prop where
  pair : ∀ sid (a b : Usize), setup.links.pair_name sid a b ⦃ r => bytes r.val = psid (bytes sid.val) a.val b.val ⦄
  close : ∀ {p π} sid dg (o : Usize) (r : U8) (m : Slice U8), PairsIs p π → o.val < π.set.length → m.length < 2 ^ 40 →
    setup.links.«seal» p sid dg o r m ⦃ y => bytes y.val = sealed π (bytes sid.val) (bytes dg.val) o.val r.val (bytes m.val) ∧ y.length = m.length + 32 ⦄
  unclose : ∀ {p π} sid dg (o : Usize) (r : U8) (y : Slice U8), PairsIs p π → o.val < π.set.length → y.length < 2 ^ 40 →
    setup.links.«open» p sid dg o r y ⦃ m => m.map (bytes ·.val.val) = unsealed π (bytes sid.val) (bytes dg.val) o.val r.val (bytes y.val) ∧
      ∀ x ∈ m, x.val.length + 32 = y.length ⦄

/-- **Transfers.** A turn takes any bytes, and its reply has the length of the turn. -/
class Transfers.Laws [Ext] (O : outParam Grown) : Prop where
  grows : ∀ a b, setup.transfers.grows a b ⦃ g => g ↔ Grows a.val b.val ⦄
  size : ∀ (turn : Usize) g (count : Usize), count.val = 341 → setup.transfers.bytes turn g count ⦃ r => r.val = turnBytes turn.val g ⦄
  twins : ∀ (s : Slice U8) (n : Usize), 64 * n.val ≤ s.length →
    setup.transfers.twins s n ⦃ r => r.val.val.map (strs ·.val) = (cut 64 n.val (bytes s.val)).map (cut 32 2) ⦄
  new : ∀ sid (own partner : Usize) (h : setup.transfers.Handed) (count : Usize) {wide other}, Holding h.wide.val wide → Holding h.other.val other →
    count.val = 341 → setup.transfers.Pair.new sid own partner h count ⦃ p => EndIs p (.start (bytes sid.val) own.val partner.val wide other) ⦄
  turn : ∀ {p e d key} (turn : Usize) (y : Slice U8), EndIs p e → DrawsIs d key → p.turn turn d y ⦃ r => let x := e.turn O key turn.val (bytes y.val)
    outcome (bytes ·.val) r.1 = x.1 ∧ EndIs r.2 x.2 ∧ ∀ out, x.1 = .ok out → out.length = turnBytes turn.val (Grows e.own e.partner) ⦄
  sending : ∀ {p e}, EndIs p e → setup.transfers.Pair.impl.sending p ⦃ r =>
    Option.Rel (fun s y => bytes s.val = y ∧ y.length = 64 * 341) r.1 e.sending ∧ EndIs r.2 { e with sending := none } ⦄
  receiving : ∀ {p e}, EndIs p e → setup.transfers.Pair.impl.receiving p ⦃ r =>
    Option.Rel (PickedIs 341) r.1 e.receiving ∧ EndIs r.2 { e with receiving := none } ⦄

/-- **Links are those of the text**, on the laws of pairs. -/
def Links.Claim : Prop := ∀ [Ext], Words64 → ∀ [Streams.Laws], Links.Laws
/-- **Transfers are those of the text**, on the laws of sponges, draws, names and trees. -/
def Transfers.Claim : Prop := ∀ [Ext], Words64 → ∀ O [Sponges.Laws] [Streams.Laws] [Trees.Laws] [Trees.Grows O], Transfers.Laws O

end Refine.GlazeLasting.Setup
