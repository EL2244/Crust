import Refine.MoulinBlock.Statement.Sets
import Refine.MoulinUnaided.Statement.Load
/-! # Lifting and the online rounds at the sets of blocks

A block ends in the calls of moulin-unaided for lifting, and its attempts run the online rounds of moulin-unaided. Refine.MoulinUnaided claims
these calls at the sets of batches. The calls that read the parameters are claimed here at the sets of blocks, against the
model with blocks. Rounds 1 and 4 and the last step read no parameter, so their claims in Refine.MoulinUnaided serve as they stand. -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided Finset
open _root_.MoulinUnaided (KeyVec)
open Refine.MoulinUnaided (Setting Word Elt KeyIs MatrixIs Reads Gives slots AttemptIs RowsAre SentWIs SentVIs SentCheckIs)
open _root_.Block (Fetched packed)
open MoulinTracked.Signer (Slot)

/-- What all attempts of a block read. -/
structure LoadedIs (c : Setting) (l : online.Loaded) : Prop where
  key : KeyIs l.key c.pk
  table : moulin_core.pick.OffsetTable.new l.key.matrix = ok l.table
  params : ParamsAre l.params c.k
  slots : Below P l.slots.val (Fin.append (slots c.d.s1) (slots c.d.s2))
  gram : Below P l.gram.val c.d.gamma
/-- Attempt a of what a party fetched, with the returned sums d and dw. -/
def settingOf [g : Grade] (me : Fetched) (party first : Bool) (pk : PK) (d : KeyVec) (dw : Fin 768 → Fp) (a : Slot) : Setting :=
  ⟨party, first, g.size, pk, d, dw, liftVec g.size.lift₁ (me.pub a).1 0, me.attempt first pk.A a⟩

variable [X : Ext]
/-- Round 2, on any returned W'. -/
def OpenV : Prop := ∀ H, Reads H → ∀ c s l (mu : Array U8 64#usize) (w : Array U64 768#usize) W',
  SentWIs c s → LoadedIs c l → Below P w.val W' →
  online.open_v s l mu w ⦃ r => ∃ m, Gives H (c.a.openV c.first call (rowOf c.k) c.d c.pk.A (bytes mu.val) W') m ∧
    Option.Rel (fun r m => SentVIs c H (bytes mu.val) W' m.1 r.1 ∧ Word r.2 m.2) r m ⦄
/-- Round 3, on any returned v'. The cells that v' admits follow the kit's window. -/
def OpenCheck : Prop := ∀ c H mu W' p s params v (v' : Fp), SentVIs c H mu W' p s → ParamsAre params c.k → Word v v' →
  online.open_check s params v ⦃ r => SentCheckIs c H mu W' p r.1 ∧ Elt r.2 (c.a.openCheck (rowOf c.k) c.d p.c c.dw W' v') ⦄
/-- The lifted share of y with the packed commitment less mw, the attempt on any returned dw, and what all attempts read
on any returned d. Dithers are at most 2^62 in size. -/
def Lifting : Prop := ∀ [g : Grade] (me : Fetched) party first pk d dw a params, ParamsAre params g.size →
  let c := settingOf me party first pk d dw a
  (∀ m rows (pad : Slice U64) (e₁ e₂ : Slice I64), MatrixIs m pk.rho pk.A → RowsAre c (me.pub a) rows →
    Below P pad.val (Fin.append (me.pads.1 a).1 (me.pads.1 a).2) → IntsAre e₁.val (me.dithers a).1 →
    IntsAre e₂.val (me.dithers a).2 → size (me.dithers a).1 ≤ 2 ^ 62 → size (me.dithers a).2 ≤ 2 ^ 62 →
    batch.lifting.hide_commitment params m rows pad e₁ e₂ ⦃ r => Below q r.1.val (me.lifted first a).1 ∧
      Below P r.2.val (packed pk.A (me.lifted first a) - (me.batch.2.2 a).2.2) ⦄) ∧
  (∀ rows (y : alloc.vec.Vec U32) (sums : Slice U64), RowsAre c (me.pub a) rows → (party → Below q y.val (me.lifted first a).1) →
    Below P sums.val dw → batch.lifting.attempt params rows y sums ⦃ t => AttemptIs c t ⦄) ∧
  ∀ key (sums : Slice U64), KeyIs key pk → Below P (sums.val.take 2944) d.values →
    batch.lifting.loaded key params sums ⦃ l => LoadedIs c l ⦄
end Refine.MoulinBlock
