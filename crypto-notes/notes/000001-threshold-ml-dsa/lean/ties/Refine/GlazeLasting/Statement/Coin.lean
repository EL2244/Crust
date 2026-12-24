import Refine.GlazeLasting.Statement.Lanes
import Refine.MoulinUnaided.Statement.Forms
import Refine.Glaze.Statement.Calls
import Rust.GlazeLastingCoin.Funs
/-! # The calls of layout, program and claims compute the text -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Glaze (F Four Runs Words64 cshake)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)

/-! ## Rust's values as those of the text -/
structure LayoutIs (l : layout.Layout) (L : Layout) : Prop where
  fields : L = ⟨l.per_block.val, l.blocks.val, l.groups.val, l.chain.val, l.index.val, l.tree⟩
  asked : nats l.asked.val = L.asked ∧ l.masks.val = L.masks
  fits : L.Fits
def TermsAre (v : List (Usize × U64)) (s : Terms) : Prop := List.Forall₂ (fun a b => a.1.val = b.1 ∧ Word a.2 b.2) v s
def TimesIs (x : program.Times) (y : Coin.Times) : Prop := TermsAre x.sum.val y.sum ∧ TermsAre x.squares.val y.squares ∧ x.target.val = y.target
def TapeIs (x : program.Tape) (L : Layout) (far : ℕ) : Prop := x.chain.val = L.chain ∧ x.sources.val = L.sources ∧ x.masks.val = L.masks ∧
  List.Forall₂ (fun v w => List.Forall₂ TimesIs v.val w) x.rounds.val (Coin.rounds L.chain L.index L.tree far) ∧
  TermsAre x.end.val (Coin.ending L.chain L.index)
def RecordIs (r : program.Record) (L : Layout) (ρ : Record) : Prop :=
  Holding r.squares.val ρ.squares ∧ Holding r.opened.val ρ.opened ∧ Holding r.spare.val ρ.spare ∧ ρ.Fits L
/-- Each coin holds its atoms and then 55 formed cells. The shares of the spare sums go after the first round. -/
structure ProgramIs (p : program.Program) (s : Program) : Prop where
  fits : s.L.Fits ∧ s.round ≤ s.L.rounds + 1
  tape : TapeIs p.tape s.L s.far
  counts : p.coins.val = s.L.coins ∧ p.width.val = 1 ∧ p.round.val = s.round ∧ p.used.val = s.L.served s.round + if s.L.rounds < s.round then 1 else 0
  cells : Holding p.cells.val ((List.range s.L.coins).flatMap fun k => (List.range s.L.atoms).map (s.atom k) ++
    (List.range 55).map (s.L.cells s.far (s.atom k) (s.record.q s.L k) (s.record.t s.L k) (min s.round s.L.rounds)))
  spare : Holding p.spare.val (if s.round = 0 then s.spareSums else [])
  record : RecordIs p.record s.L s.record
def LaneIs (x : claims.Lane) (y : Lane) : Prop :=
  Holding x.scale.val y.scale ∧ nats x.place.val = y.place ∧ Holding x.linear.val y.linear ∧ Word x.constant y.constant
structure LanesIs (x : claims.Lanes) (L : Layout) (y : Lanes) : Prop where
  named : x.coin.val = y.coin ∧ x.group.val = y.group ∧ x.first.val = L.source y.coin 0
  spare : nats x.spare.val = (List.range 5).map (L.spare y.group · 0)
  lanes : List.Forall₂ LaneIs x.lanes.val y.lanes
  fits : y.Fits L

/-! ## The laws -/
/-- **The layout.** new gives the layout of the text or refuses, on all numbers. -/
class Layout.Laws : Prop where
  new : ∀ per blocks groups chain comb tree, layout.Layout.new per blocks groups chain comb tree ⦃ r =>
    Option.Rel LayoutIs r (Layout.of per.val blocks.val groups.val chain.val comb.val tree) ⦄
  counts : ∀ {l L}, LayoutIs l L → l.coins ⦃ r => r.val = L.coins ⦄ ∧ l.sources ⦃ r => r.val = L.sources ⦄ ∧
    layout.Layout.impl.masks l ⦃ r => r.val = L.masks ⦄ ∧ l.squares ⦃ r => r.val = L.squares ⦄ ∧ l.used ⦃ r => r.val = L.used ⦄ ∧
    l.rounds ⦃ r => r.val = L.rounds ⦄ ∧ layout.Layout.Insts.CoreCloneClone.clone l = .ok l
  plain : ∀ {l L}, LayoutIs l L → ∀ k : Usize, k.val < L.coins → l.plain k ⦃ r => r.val = L.plain k.val ⦄
  mu : ∀ {l L}, LayoutIs l L → ∀ b j : Usize, b.val < L.blocks → j.val < 4 → l.mu b j ⦃ r => r.val = L.mu b.val j.val ⦄
  openings : ∀ {l L}, LayoutIs l L → ∀ r, l.openings r ⦃ n => n.val = L.openings r.val ⦄
  plan : ∀ {l L}, LayoutIs l L → ∀ lanes, l.plan lanes ⦃ p => p.opened.val = L.opened ∧ p.groups.val = L.groups ∧ p.lanes = lanes ⦄

/-- **The program at a party**, on shares for all slots that hold a value and on any opened values below P. -/
class Program.Laws [Ext] : Prop where
  start : ∀ {l L} (far : U64) {slots squares : Slice U64} {a b} least {opened : alloc.vec.Vec U64} {x}, LayoutIs l L → far.val < 2 ^ 63 →
    Holding slots.val a → Holding squares.val b → L.used ≤ a.length → L.used ≤ b.length → Holding opened.val x →
    program.Program.start l far slots squares least opened ⦃ r => Alike ProgramIs r (Program.start L far.val a b least x) ⦄
  next : ∀ {p s}, ProgramIs p s → p.next ⦃ r => r.2 = p ∧ Option.Rel (fun v x => Holding v.val x ∧ x.length = s.L.openings s.round) r.1 s.next ⦄
  take : ∀ {p s} {sums : Slice U64} {x}, ProgramIs p s → s.round ≤ s.L.rounds → Holding sums.val x → x.length = s.L.openings s.round →
    p.take sums ⦃ p' => ProgramIs p' (s.take x) ⦄
  record : ∀ {p s}, ProgramIs p s → program.Program.impl.record p ⦃ r => RecordIs r s.L s.record ⦄
  last : ∀ {l L r ρ} (k : Usize), LayoutIs l L → RecordIs r L ρ → k.val < L.coins → r.last l k ⦃ x => Word x (ρ.last L k.val) ⦄

/-- **The lanes and the claims of a call.** new runs without end just where a draw of the text does. -/
class Lanes.Laws [Ext] : Prop where
  new : ∀ {l L r ρ} (far : U64) (k group : Usize) view, LayoutIs l L → far.val < 2 ^ 63 → RecordIs r L ρ → k.val < L.coins → group.val < L.groups →
    Runs (claims.Lanes.new l far r k group view) (Lanes.of cshake L far.val ρ k.val group.val (bytes view.val)) fun x y =>
      LanesIs x L y ∧ y.coin = k.val ∧ y.group = group.val
  count : ∀ {l L}, LayoutIs l L → claims.Lanes.count l ⦃ r => r.val = 5 * L.squares ⦄
  shares : ∀ {x L y} {slots : Slice U64} {a}, L.Fits → LanesIs x L y → Holding slots.val a → L.used ≤ a.length →
    x.shares slots ⦃ r => Holding r.val (y.shares L a) ⦄
  claims : ∀ {l L x y r ρ} {sums : Slice U64} {df} (lambda link : Std.Array U64 4#usize) {lam lk : Four}, LayoutIs l L → LanesIs x L y → RecordIs r L ρ →
    Holding sums.val df → df.length = 5 * L.squares → Holding lambda.val (List.ofFn lam) → Holding link.val (List.ofFn lk) →
    claims.Lanes.claims x l r sums lambda link ⦃ c => Check.ClaimsAre c.val (y.claims L ρ df lam lk) ⦄

def Layout.Claim : Prop := Words64 → Layout.Laws
def Program.Claim : Prop := ∀ [Ext], Words64 → Program.Laws
def Lanes.Claim : Prop := ∀ [Ext], Words64 → Lanes.Laws

end Refine.GlazeLasting
