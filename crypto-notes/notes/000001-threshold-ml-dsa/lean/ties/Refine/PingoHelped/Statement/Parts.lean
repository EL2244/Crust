import Refine.PingoHelped.Statement.Rows
import Refine.Pingo.Statement.Relation
import Refine.Pingo.Statement.Score
import Pingo.Relation.Statement
import Pingo.Coin.Statement
import Pingo.Squares.Statement.Shape
/-! # The parts of pingo on these rows

The claims of Refine.Pingo on calls that read a row, stated again for the twenty rows of this crate. -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo Refine.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs)
open _root_.Pingo.Relation (Shared spin)

/-- x holds the nine numbers of r. -/
def Nine (x : params.Row) (r : Coin.Row) : Prop := x.t.val = r.T ∧ x.n.val = r.N ∧ x.f.val = r.f ∧ x.active.val = r.active ∧
  x.dev1.val = r.dev1 ∧ x.dev2.val = r.dev2 ∧ x.b.val = r.B4 ∧ x.level.val = r.level2 ∧ x.chain.val = r.nE
/-- On the nine numbers of a row, derive gives the others, and these are the values of the model's formulas. -/
def Derives : Prop := ∀ r ∈ rows, r.Values ∧ ∀ x, Nine x r → params.derive x ⦃ d => d.row = x ∧ OnRow d r ⦄

/-- Two facts that the model shows from Values and Sizes, and one that it shows on its own list, hold on each row, though Sizes fails on five rows. -/
def Tuned : Prop := ∀ r ∈ rows, Relation.Tuned r ∧ r.Window ∧ Squares.Wide r

/-- The turns, active places and slots of pingo are those of the model's family (on triangles and teams a pool uses turn 0 alone), and passes is its window test on the coin plus all scores. -/
def Seats : Prop := ∀ (Γ : Family) (j : Place Γ) d, OnRow d Γ.row →
  params.Row.turns d.row ⦃ n => n.val = Γ.turns ⦄ ∧
  (∀ n : Usize, n.val < Γ.turns → params.Row.actives d.row n ⦃ v => nats v.val = List.ofFn fun a => (Γ.seat j n.val a).val ⦄ ∧
    ∀ (p : Place Γ) (x : Usize), x.val = p → names.slot d.row n x ⦃ s =>
      (s.isSome ↔ Γ.Active n.val p) ∧ ∀ a ∈ s, ∃ h, Γ.seat j n.val ⟨a.val, h⟩ = p ⦄) ∧
  ∀ (c : U16) (s : Slice U16), s.length < 2 ^ 15 → names.passes d c s ⦃ b =>
    (b = true ↔ Γ.row.InWindow (Coin.total (c.val : Coin.Score) Finset.univ fun a : Fin s.length => (s.val[a.val]!).val)) ⦄

/-- The lengths of a masked kappa and of a proof. -/
def Lengths : Prop := ∀ (Γ : Family) d (ℓ : engine.Layout), Words64 → OnRow d Γ.row → ℓ.attempts.val < 2 ^ 16 →
  names.kappa_len d ⦃ r => r.val = (128 * (Relation.kappaSize + Γ.row.extra) + 7) / 8 ⦄ ∧
  names.proof_len d ℓ ⦃ r => r.val =
    32 + 64 * Nat.clog 2 ℓ.attempts.val + ((∑ e : Relation.Entry, (e.size + Γ.row.extra)) + 7) / 8 + 32 * 19 ⦄

/-- At the sizes of these rows, Seeds::new gives a value on the right count of seeds. Refine.Pingo.Makes says which. -/
def Makes : Prop := Words64 → ∀ r ∈ rows, ∀ N (S : Fin r.T ↪ Fin N) (set : Slice Usize) (f me : Usize) v, N ≤ 64 →
  nats set.val = List.ofFn (S · |>.val) → f.val = r.f → me.val < r.T → v.length = (r.T - 1).choose r.f →
  seeds.Seeds.new set f me v ⦃ s => s.isSome ⦄

def Numbers : Prop := Derives ∧ Tuned ∧ Seats ∧ Lengths ∧ Makes

/-- plain is line 1 of the model's program for the score, with its real constants, in these ranges. -/
def Lines : Prop := ∀ d r, OnRow d r → ∀ (kc : Std.Array I64 256#usize) (g : Slice I128) κ c γ,
  IntsAre kc.val (spin c (Relation.whole κ)) → IntsAre g.val γ → ∑ k, spin c (Relation.whole κ) k ^ 2 ≤ (r.Bt : ℤ) ^ 2 →
  (∀ t, |γ t| < 2 ^ 96) → score.plain d.b kc g ⦃ x => x.val = Scores.unitsOf r κ c γ ∧ |x.val| < 2 ^ 111 ⦄
/-- rounded gives nothing and reads nothing if the pad has no room. Else it gives the model's score on the first try that is kept,
and it fails to end only if no try is kept. -/
def Rounds : Prop := ∀ d r, OnRow d r → ∀ s f i, Gives s f i → ∀ (k c : Std.Array I64 256#usize) (l : glaze.latent.Latent) κ y γ,
  IntsAre k.val (Relation.whole κ) → (∀ t, |κ t| < 2 ^ 31) → IntsAre c.val y → (∀ t, |y t| ≤ 1) → IntsAre l.g.val γ → (∀ t, |γ t| < 2 ^ 96) →
  if ∑ t, spin y (Relation.whole κ) t ^ 2 ≤ (r.Bt : ℤ) ^ 2 then
    Runs (score.rounded s d k c l) (dither f i) fun x u =>
      x.1.map (·.val) = some (Squares.scored (Scores.unitsOf r κ y γ) u.1.1 u.1.2.1 u.1.2.2) ∧ Gives x.2 f u.2
  else score.rounded s d k c l = .ok (none, s)
def Scoring : Prop := Lines ∧ Rounds

/-- On honest secrets, entries is the model's program Entries: it passes just where the model's test does, with its values. -/
def Fills : Prop := Words64 → ∀ d r st nm P w x, OnRow d r → IsPublic st nm P → IsSecret w x P → x.Honest r P →
  relation.entries d st w ⦃ v ok => (if ok then some (ints v.val) else none) = (x.entries r P).map fun s => order s.entry ⦄
/-- prove sends the model's folding, and point gives the model's point of the check value on any sent values. -/
def Proves : Prop := Words64 → ∀ d r st nm P (masked : Slice I128) (fold : Slice field.Fe) μ, OnRow d r → IsPublic st nm P →
  masked.length = 311 → Holds fold.val μ → μ.length = 19 →
  (∀ (s : Shared ℤ) (x : Slice I128) kappa sums, ints x.val = order s.entry → IntsAre kappa.val s.kappa →
    (nats sums.val).map Nat.cast = List.ofFn s.sums → relation.prove d st x kappa sums masked fold ⦃ y =>
      Holds y.val (folding r P nm (s.map Int.cast) (ints masked.val) μ) ⦄) ∧
  ∀ (s : Shared F) sent v (masks kappa : Slice field.Fe) m sums, (∀ x ∈ masked.val, |x.val| < 2 ^ 126) → Holds sent.val v →
    Holds masks.val m → m.length = 311 → (∀ e, s.entry e = ((ints masked.val)[e.index]! + e.centre : ℤ) - m[e.index]!) →
    Holds kappa.val (List.ofFn s.kappa) → Holds sums.val (List.ofFn s.sums) →
    relation.point d st masked sent masks fold kappa sums ⦃ y => Is y (checkPoint r P nm s (ints masked.val) v μ) ⦄
def Proving : Prop := Fills ∧ Proves

end Refine.PingoHelped
