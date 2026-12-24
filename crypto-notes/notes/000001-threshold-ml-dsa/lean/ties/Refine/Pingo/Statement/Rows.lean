import Refine.Pingo.Statement.Values
import Pingo.Squares.Statement.Scan
/-! # Rows, tables and squares -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Coin (Row rows)

/-- The numbers d, but for the fields b and level of its row, are those of the model's row r. -/
structure IsRow (d : params.Derived) (r : Row) : Prop where
  (T : d.row.t.val = r.T) (N : d.row.n.val = r.N) (f : d.row.f.val = r.f) (active : d.row.active.val = r.active)
  (dev1 : d.row.dev1.val = r.dev1) (dev2 : d.row.dev2.val = r.dev2) (nE : d.row.chain.val = r.nE) (Bt : d.b.val = r.Bt)
  (v0 : d.low.val = r.v0) (v1 : d.high.val = r.v1) (far : d.far.val = r.far) (half : d.half.val = r.half)
  (theta : d.tolerance.val = r.theta) (extra : d.extra.val = r.extra)
/-- d holds one of the model's first ten rows. -/
def OnRow (d : params.Derived) (r : Row) : Prop := IsRow d r ∧ r ∈ rows.take 10

/-- The crate lists the model's first ten rows, row finds just these, and derive gives their numbers. -/
def Derives : Prop := List.Forall₂ (fun x r => params.derive x ⦃ d => d.row = x ∧ OnRow d r ⦄) params.ROWS.val (rows.take 10) ∧
  (∀ t n a, params.row t n a ⦃ r => r = params.ROWS.val.find? fun x => x.t = t ∧ x.n = n ∧ x.active = a ⦄) ∧
  params.ROWS.val.map (fun x => (x.b.val, x.level.val)) = (rows.take 10).map fun r => ((r.B4 : ℤ), (r.level2 : ℤ))

/-- Sizes, centres, the tails and ends of the shells and the tables of the coin are the model's. -/
def Tabled : Prop := params.SIZES ⦃ s => ∀ e : Relation.Entry, (s.val[e.index]!).val = e.size ⦄ ∧
  (∀ (e : Relation.Entry) (i : Usize), i.val = e.index → params.centre i ⦃ c => c.val = e.centre ⦄) ∧
  params.KAPPA_SIZE.val = Relation.kappaSize ∧
  params.TAILS ⦃ s => ∀ l < 16, (s.val[l]!).val = Scores.start l ⦄ ∧ (∀ l < 16, (params.ENDS.val[l]!).val = Scores.ends l) ∧
  coin.THRESHOLDS.val.map (nats ·.val) = [List.ofFn Coin.low.th, List.ofFn Coin.high.th] ∧
  coin.ALIASES.val.map (nats ·.val) = [List.ofFn (Coin.low.al · |>.val), List.ofFn (Coin.high.al · |>.val)] ∧
  nats names.KAPPA_SIZES.val = .replicate 128 Relation.kappaSize

/-- Turns, active places and slots are those of the model's family, and passes is its window test on the coin plus all scores. -/
def Seats : Prop := ∀ (Γ : Family) (j : Place Γ) d, OnRow d Γ.row →
  params.Row.turns d.row ⦃ n => n.val = Γ.turns ⦄ ∧
  (∀ n : Usize, n.val < Γ.turns → params.Row.actives d.row n ⦃ v => nats v.val = List.ofFn fun a => (Γ.seat j n.val a).val ⦄ ∧
    ∀ (p : Place Γ) (x : Usize), x.val = p → names.slot d.row n x ⦃ s =>
      (s.isSome ↔ Γ.Active n.val p) ∧ ∀ a ∈ s, ∃ h, Γ.seat j n.val ⟨a.val, h⟩ = p ⦄) ∧
  ∀ (c : U16) (s : Slice U16), s.length < 2 ^ 15 → names.passes d c s ⦃ b =>
    (b = true ↔ Γ.row.InWindow (Coin.total (c.val : Coin.Score) Finset.univ fun a : Fin s.length => (s.val[a.val]!).val)) ⦄

/-- The three programs for squares are the model's: three at its four settings on the low bits of any word, four on all words, and
rest on factors below 2^100. -/
def Scans : Prop := Words64 →
  (∀ s ∈ [squares.NORM, squares.PAD, squares.RANK, squares.RADIUS], ∀ n, squares.three n s ⦃ r =>
    ints r.val = List.ofFn (Squares.scan (n.val % 2 ^ s.bits.val : ℕ) s.bits.val s.tries.val) ⦄) ∧
  [squares.NORM, squares.PAD, squares.RANK, squares.RADIUS].map (fun s => (s.bits.val, s.tries.val)) =
    [(20, 32), (24, 43), (34, 98), (34, 34)] ∧
  (∀ n, squares.four n ⦃ r => ints r.val = List.ofFn (Squares.four n.val) ⦄) ∧
  (∀ a b, ∃ r, squares.rest a b = .ok r) ∧ ∀ a b : U128, a.val < 2 ^ 100 → b.val < 2 ^ 100 → squares.rest a b ⦃ r =>
    let x := Squares.rest (a.val * b.val); ints r.val = [x.1, x.2.1, x.2.2] ⦄

def Numbers : Prop := Derives ∧ Tabled ∧ Seats

end Refine.Pingo
