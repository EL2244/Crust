import Refine.GlazeLevers.Statement.Lanes
import Refine.GlazeLasting.Statement.Coin
import Rust.GlazeLeversCoin.Funs
/-! # The calls of program and claims compute the text -/
noncomputable section
namespace Refine.GlazeLevers
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_levers Classical
open Glaze (F Four Runs Words64 cshake)
open _root_.Refine.MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open GlazeLasting (TermsAre Alike)

/-! ## Rust's values as those of the text -/
def TimesIs (x : program.Times) (y : GlazeLasting.Coin.Times) : Prop := TermsAre x.sum.val y.sum ∧ TermsAre x.squares.val y.squares ∧ x.target.val = y.target
def threes (x : List (Std.Array Usize 3#usize)) : List (ℕ × ℕ × ℕ) := x.map fun y => (y.val[0]!.val, y.val[1]!.val, y.val[2]!.val)
def TapeIs (x : program.Tape) (L : Layout) (far : ℕ) : Prop := x.chain.val = L.chain ∧ x.sources.val = L.sources ∧ x.masks.val = L.masks ∧
  List.Forall₂ (fun v w => List.Forall₂ TimesIs v.val w) x.rounds.val (Coin.rounds L.chain L.index L.tree far) ∧
  TermsAre x.end.val (GlazeLasting.Coin.ending L.chain L.index) ∧ threes x.crosses.val = L.crosses
def RecordIs (r : program.Record) (L : Layout) (ρ : Record) : Prop := Holding r.squares.val ρ.squares ∧ Holding r.opened.val ρ.opened ∧ ρ.Fits L
/-- Each coin of the block holds its atoms and then 55 formed cells. -/
structure ProgramIs (p : program.Program) (s : Program) : Prop where
  fits : (s.L.Fits ∧ s.L.Real) ∧ s.round ≤ s.L.rounds + 1
  tape : TapeIs p.tape s.L s.far
  counts : p.coins.val = s.L.per ∧ p.round.val = s.round ∧ p.used.val = s.L.served s.round + if s.L.rounds < s.round then 1 else 0
  cells : Holding p.cells.val ((List.range s.L.per).flatMap fun w => (List.range s.L.atoms).map (s.atom w) ++
    (List.range 55).map (s.L.cells s.far (s.atom w) (s.record.q s.L w) (s.record.t s.L w) (min s.round s.L.rounds)))
  record : RecordIs p.record s.L s.record
def LaneIs (x : claims.Lane) (y : Lane) : Prop := List.Forall₂ (TermsAre ·.val ·) x.forms.val y.forms ∧ nats x.place.val = y.place ∧
  Holding x.linear.val y.linear ∧ Word x.constant y.constant
structure LanesIs (x : claims.Lanes) (L : Layout) (y : Lanes) : Prop where
  named : x.coin.val = y.coin ∧ x.group.val = y.group
  differences : List.Forall₂ (TermsAre ·.val ·) x.differences.val (y.differences L)
  lanes : List.Forall₂ LaneIs x.lanes.val y.lanes
  fits : y.Fits L
/-- The lists hold a share for each slot, and one for each slot of a product. -/
def Layout.Holds (L : Layout) (slots products : List F) : Prop := 256 * L.samples ≤ slots.length ∧ 256 * L.products.length ≤ products.length

/-! ## The laws -/
/-- **The program of a block at a party**, on elements below P. take asks a round that is due. -/
class Program.Laws [Ext] : Prop where
  places : ∀ {l L} (block : Usize), LayoutIs l L → block.val < L.blocks → program.square_places l block ⦃ r => nats r.val = L.squarePlaces block.val ⦄
  squares : ∀ {l L} (block : Usize) {products : Slice U64} {b : List F}, LayoutIs l L → block.val < L.blocks → Holding products.val b → 256 * L.samples ≤ b.length →
    program.squares l block products ⦃ r => Holding r.val ((L.squarePlaces block.val).map (b[·]!)) ⦄
  spare : ∀ {l L} {slots products : Slice U64} {a b}, LayoutIs l L → Holding slots.val a → Holding products.val b → L.Holds a b →
    program.spare_sums l slots products ⦃ r => Holding r.val (L.spareSums a b) ⦄
  start : ∀ {l L} (far : U64) (block : Usize) {slots products : Slice U64} {a b} least {opened : alloc.vec.Vec U64} {x}, LayoutIs l L → far.val < 2 ^ 63 →
    block.val < L.blocks → Holding slots.val a → Holding products.val b → L.Holds a b → Holding opened.val x →
    program.Program.start l far block slots products least opened ⦃ r => Alike ProgramIs r (Program.start L far.val block.val a b least x) ⦄
  next : ∀ {p s}, ProgramIs p s → p.next ⦃ r => Option.Rel (fun v x => Holding v.val x ∧ x.length = s.L.openings s.round) r s.next ⦄
  take : ∀ {p s} {sums : Slice U64} {x}, ProgramIs p s → s.round ≤ s.L.rounds → Holding sums.val x → x.length = s.L.openings s.round →
    p.take sums ⦃ p' => ProgramIs p' (s.take x) ⦄
  record : ∀ {p s}, ProgramIs p s → program.Program.impl.record p ⦃ r => RecordIs r s.L s.record ⦄
  last : ∀ {l L r ρ} (k : Usize), LayoutIs l L → RecordIs r L ρ → r.last l k ⦃ x => Word x (ρ.last L k.val) ⦄

/-- **The lanes and the claims of a call.** new runs without end just where a draw of the text does. -/
class Lanes.Laws [Ext] : Prop where
  new : ∀ {l L r ρ} (far : U64) (k group : Usize) view, LayoutIs l L → far.val < 2 ^ 63 → RecordIs r L ρ → k.val < L.coins → group.val < L.groups →
    Runs (claims.Lanes.new l far r k group view) (Lanes.of cshake L far.val ρ k.val group.val (bytes view.val)) fun x y =>
      LanesIs x L y ∧ y.coin = k.val ∧ y.group = group.val
  count : ∀ {l L}, LayoutIs l L → claims.Lanes.count l ⦃ r => r.val = 5 * L.squares ⦄
  shares : ∀ {x L y} {slots : Slice U64} {a}, L.Fits → LanesIs x L y → Holding slots.val a → 256 * L.samples ≤ a.length →
    x.shares slots ⦃ r => Holding r.val (y.shares L a) ⦄
  claims : ∀ {l L x y} {spare sums : Slice U64} {ss df : List F} (lambda link : Std.Array U64 4#usize) {lam lk : Four}, LayoutIs l L → LanesIs x L y →
    Holding spare.val ss → ss.length = 5 * L.groups → Holding sums.val df → df.length = 5 * L.squares → Holding lambda.val (List.ofFn lam) →
    Holding link.val (List.ofFn lk) → claims.Lanes.claims x l spare sums lambda link ⦃ c => GlazeLasting.Check.ClaimsAre c.val (y.claims L ss df lam lk) ⦄

def Program.Claim : Prop := ∀ [Ext], Words64 → Program.Laws
def Lanes.Claim : Prop := ∀ [Ext], Words64 → Lanes.Laws

end Refine.GlazeLevers
