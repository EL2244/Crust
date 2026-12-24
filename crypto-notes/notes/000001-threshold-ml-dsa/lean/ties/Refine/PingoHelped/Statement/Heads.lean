import Refine.PingoHelped.Statement.Pieces
import Refine.PingoHelped.Statement.Parts
import Rust.PingoHelpedKeys.Funs
/-! # The calls on rows and plans

The claims are on the build with no feature. The feature dealer, which tests and benchmarks turn on, adds two rows on dealt masks, and
the claims that read a table are false there. The allocator never refuses. -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest)
open List (ofFn range)
open glaze_helped

/-- r holds the numbers of l, with zeros in empty slots. -/
def IsLine (r : rows.Row) (l : Line) : Prop := Nine r.base l.base ∧ (match r.kind with | .Ramp => 0 | .Teams => 1 | .Triangle => 2) = l.kind ∧
  r.stock = l.stock ∧ nats r.piece.val = [l.piece.1, l.piece.2] ∧ r.cell.val = l.cell ∧ r.dealt = l.dealt ∧
  r.estimates.val.map (fun e => (e.size.val, nats e.noise.val, ints e.beta.val)) = (range 3).map fun s =>
    let e := l.estimates.getD s (0, (0, 0), []); (e.1, [e.2.1.1, e.2.1.2], (range 7).map fun a => ((e.2.2.getD a 0 : ℕ) : ℤ))
def IsPlan (p : rows.Plan) (x : Plan) : Prop := IsLine p.row x.line ∧ p.approvers.val = x.approvers ∧ p.closed = x.closed ∧
  nats p.lists.val = x.lists ∧ p.receivers.val = x.receivers ∧ p.forms.val = x.forms

/-- The tables of the crate hold these rows, and find and find_dealt give the listed row with the numbers asked for, or none. -/
def Tables : Prop := rows.ROWS ⦃ a => List.Forall₂ IsLine a.val online ⦄ ∧ rows.ahead ⦃ a => List.Forall₂ IsLine a.val aheadLines ⦄ ∧
  rows.DEALT_ROWS ⦃ a => List.Forall₂ IsLine a.val dealtLines ⦄ ∧
  (∀ k s n a, rows.find k s n a ⦃ o => ∀ r, o = some r ↔ (∃ l ∈ online, IsLine r l) ∧ r.kind = k ∧ r.stock = s ∧ r.base.n = n ∧ r.base.active = a ⦄) ∧
  ∀ n c, rows.find_dealt n c ⦃ o => ∀ r, o = some r ↔ (∃ l ∈ dealtLines, IsLine r l) ∧ r.base.n = n ∧ r.cell = c ⦄

/-- y is the plan p if it meets V, and else a refusal. -/
def Built (V : Plan → Prop) (p : rows.Plan) (y : core.result.Result rows.Plan Abort) : Prop :=
  y = if ∃ x, IsPlan p x ∧ V x then .Ok p else .Err .Refused
/-- new, ahead and dealt take any values, and close any valid plan. -/
def Builds : Prop := Words64 → ∀ (r : rows.Row) (a b : Usize) (c : U8) (v : alloc.vec.Vec U64),
  rows.Plan.new r a v.deref ⦃ Built Plan.Online ⟨r, a, false, v, 0#usize, 0#u8⟩ ⦄ ∧
  rows.Plan.ahead r c v.deref ⦃ Built Plan.Ahead ⟨r, 0#usize, false, v, 0#usize, c⟩ ⦄ ∧
  rows.Plan.dealt r a b ⦃ Built Plan.Dealt ⟨r, a, false, .new _, b, 0#u8⟩ ⦄ ∧
  ∀ p x, IsPlan p x → x.Valid → rows.Plan.close p ⦃ Built Plan.Online { p with closed := true } ⦄

/-- read takes any bytes, and gives the plan of a head or the refusal of the text. -/
def ReadsPlan : Prop := Words64 → ∀ r s, Left r s → rows.Plan.read r ⦃ y r' => r'.b = r.b ∧ match (planned s).run with
  | some (.ok x) => ∃ p, y = .Ok p ∧ IsPlan p x.1 ∧ Left r' x.2
  | some (.error e) => y = .Err e
  | none => False ⦄
/-- The text reads just the heads of valid plans. -/
def OneHead : Prop := ∀ b x s, (planned b).run = some (.ok (x, s)) ↔ x.Valid ∧ b = x.head ++ s

/-- On a valid plan, each call gives the value of the text. -/
def Listed : Prop := Words64 → ∀ p x, IsPlan p x → x.Valid →
  rows.Plan.bytes p ⦃ v => bytes v.val = x.head ⦄ ∧ rows.Plan.all p ⦃ v => v.val = x.all ⦄ ∧ rows.Plan.named p = .ok x.named ∧
  rows.Plan.turns p ⦃ v => v.val = x.turns ⦄ ∧ rows.Plan.is_open p = .ok (decide x.IsOpen) ∧ rows.Plan.widest p ⦃ v => v.val = x.widest ⦄ ∧
  rows.Plan.level p ⦃ v => v.val = x.level ⦄ ∧ rows.Plan.seeded p ⦃ r => ∃ v, r = .Ok v ∧ nats v.val = x.seeded ⦄ ∧
  rows.Plan.pieces p ⦃ r => ∃ v, r = .Ok v ∧ v.val.map (fun y => (y.1.val, y.2.val)) = x.pieces ⦄ ∧
  (∀ i, rows.Plan.rests p i ⦃ r => ∃ v, r = .Ok v ∧ nats v.val = if i.val < x.row.N then x.rests i.val else [] ⦄) ∧
  (∀ A, rows.Plan.can_be_active p A = .ok (decide (x.CanBeActive A.val))) ∧
  (∀ V S, rows.Plan.approving p V S = .ok (decide (x.Approving V.val S.val))) ∧
  rows.Row.lists p.row ⦃ v => v.val = x.line.count ⦄ ∧ rows.Row.lcm p.row ⦃ v => v.val = x.line.lcm ⦄ ∧
  rows.Row.scale p.row ⦃ v => v.val = x.line.scale ⦄

/-- The sets for the key check can be active and hold the party, and each such set has the rest of one of them. -/
def Covers : Prop := ∀ k : Keyed, k.x.Valid → k.i < k.x.row.N → (∀ A ∈ k.x.rests k.i, k.x.CanBeActive A ∧ A.testBit k.i) ∧
  ∀ A, k.x.CanBeActive A → A.testBit k.i → ∃ B ∈ k.x.rests k.i, k.rest A = k.rest B

/-- Pairs, holders of pieces, groups of estimates and, on masks from seeds, groups of T - f signers have at most g members, and g is at most N - f. A root of a
larger set would hash no seed. -/
def Levels : Prop := ∀ x : Plan, x.Valid → 2 ≤ x.level ∧ (∀ G ∈ x.holders, size G ≤ x.level) ∧ (∀ e ∈ x.line.estimates, e.1 ≤ x.level) ∧
  (x.line.dealt = false → x.row.T - x.row.f ≤ x.level) ∧ x.level ≤ x.row.N - x.row.f

def Planning : Prop := Tables ∧ Builds ∧ ReadsPlan ∧ OneHead ∧ Listed ∧ Covers ∧ Levels

end Refine.PingoHelped
