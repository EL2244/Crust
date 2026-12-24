import LargeTables.Proof.Wire.Ends.Defs
import LargeTables.Proof.Signer.Use.Sound

/-! # What the caller and the record keep -/
noncomputable section
namespace LargeTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Shares Plus firstAdmitted)
open MoulinCores (Chal)
open LargeTables.Signer.Using (baseOf tossed Valid Bound)
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key)

/-- The invariant Local of Proof/Signer/Use, for any notion D of dead positions. -/
structure Loc (D : Listing p → ℕ → Prop) (B : Book p) : Prop where
  honest : ∀ j y, B.mark j y ≠ none → j ∉ C ∧ y ∈ B.made
  free : ∀ j a, B.mark j (.attempt a) = some .free → a ∈ B.committed
  called : ∀ j, ∀ v ∈ B.called j, j ∈ v.list.signers ∧ j ∉ C ∧ Valid v.list ∧ baseOf v.list ∈ B.called j ∧
    Bound B j v.list.coin (.coin v.list.coin) ∧ (∀ y ∈ v.list.all, B.mark j y ≠ none) ∧ ∀ t, v.toss = some t → tossed v.list t ∈ B.called j
  once : ∀ j, ∀ v ∈ B.called j, ∀ v' ∈ B.called j, v.list.coin = v'.list.coin → v.list = v'.list
  toss : ∀ j, ∀ v ∈ B.called j, ∀ v' ∈ B.called j, v.list.coin = v'.list.coin → ∀ t t', v.toss = some t → v'.toss = some t' → t = t'
  /-- The three forms of a view. -/
  form : ∀ j, ∀ v ∈ B.called j, (v.toss = none → v = baseOf v.list) ∧ (v.counts = [] → v.numbers = []) ∧ (v.counts ≠ [] → v.toss ≠ none ∧
    (∀ c ∈ v.counts, 0 < c) ∧ v.sent ≤ v.list.positions.length ∧ v.numbers.length = v.list.positions.length ∧ before v ∈ B.called j)
  /-- The views of step 3 on one coin form a chain. -/
  chain : ∀ j, ∀ v ∈ B.called j, ∀ v' ∈ B.called j, v.list.coin = v'.list.coin → v.counts ≠ [] → v.counts.length ≤ v'.counts.length →
    v.counts <+: v'.counts ∧ v.numbers = v'.numbers
  /-- An open list holds the last view, and its items. -/
  opened : ∀ j n o, B.lists j n = some o → o.view ∈ B.called j ∧ o.view.list.coin = n ∧
    (∀ v ∈ B.called j, v.list.coin = n → (o.view.toss = none → v = o.view) ∧ v.counts.length ≤ o.view.counts.length) ∧
    ∀ y ∈ o.view.list.all, B.mark j y = some (.listed n)
  kits : ∀ j (l : Listing p) i κ, baseOf l ∈ B.called j → l.At i (.kit κ) → Bound B j l.coin (.kit κ)
  held : ∀ j (l : Listing p) i y, baseOf l ∈ B.called j → l.At i y → Bound B j l.coin y ∨ D l i
  pair : ∀ j (l l' : Listing p) i i' y, baseOf l ∈ B.called j → baseOf l' ∈ B.called j → l ≠ l' → l.At i y → l'.At i' y → D l i ∨ D l' i'
  single : ∀ j (l l' : Listing p) i i' κ, baseOf l ∈ B.called j → baseOf l' ∈ B.called j → l.At i (.kit κ) → l'.At i' (.kit κ) → l = l'
  tried : ∀ j, ∀ v ∈ B.called j, ∀ x ∈ v.list.positions, x.attempt ∈ B.committed

/-- The challenge that Pick gives on the shift y. -/
def pickOn (l : Listing p) (w : Moulin.Digits) (y : Plus) : Option Chal :=
  firstAdmitted fun j => sampleInBall (g (take 48 (g (take 64 (g (take 64 (g key.pub.pk.encode) ++ l.msg)) ++ w1Encode (p.base.candidate key.1.2 w y j)))))
/-- The challenges are those of Pick at all positions, on shifts that stand in the table. -/
def Picked (T : Shifts p) (l : Listing p) (t : p.Toss) (chals : List Chal) : Prop := chals.length = l.positions.length ∧
  ∀ i (h : i < chals.length), ∃ y, T (t, l, i) = some y ∧ pickOn g key l (position (baseOf l) i).commit y = some chals[i]

/-- What holds of the state on all replies. -/
structure Kept (s : State R) : Prop where
  loc : Loc C (fun _ _ => True) s.desk.book
  keyed : ∀ k ∈ s.desk.book.key, k = key.pub
  marks : ∀ j y, s.desk.book.mark j y ≠ none → s.named y ≠ none
  shared : s.shared → s.desk.book.key ≠ none ∧ ∃ y, ∀ c, (s.desk.mine c).key = keyPoints C' 0 y c
  named : ∀ y m seen, s.named y = some (m, seen) → m.item = y ∧ m.Right ∧ y ∈ seen ∧ seen ⊆ s.desk.book.made ∧ s.shared ∧
    ∀ c, only (· = y) (s.desk.mine c) = only (· = y) (m.learn C' 0 {} 0 c (s.desk.mine c))
  unmade : (∀ a, .attempt a ∉ s.desk.book.made → s.vault.nonces a = 0) ∧ ∀ κ, .kit κ ∉ s.desk.book.made → s.vault.kits κ = ⟨0, 0, 0⟩
  committed : (∀ j a, (j, a) ∈ s.desk.committed → a ∈ s.desk.book.committed ∧ s.desk.book.mark j (.attempt a) ≠ none) ∧
    ∀ a ∈ s.desk.book.committed, ∃ j, (j, a) ∈ s.desk.committed
  picks : (∀ j, ∀ v ∈ s.desk.book.called j, ∀ t, v.toss = some t → ∃ chals, Picked g key s.desk.shifts v.list t chals) ∧
    ∀ j n o t, s.desk.book.lists j n = some o → o.view.toss = some t → Picked g key s.desk.shifts o.view.list t o.chals
/-- The record follows the state. -/
structure Follows (s : State R) (B : Rec R) : Prop where
  commits : ∀ j a, j ∈ B.who (.commit a) ↔ (j, a) ∈ s.desk.committed
  lists : ∀ j l, j ∈ B.who (.list l) ↔ baseOf l ∈ s.desk.book.called j
  numbers : ∀ j v, j ∈ B.who (.number v) ↔ v ∈ s.desk.book.called j ∧ v.toss ≠ none ∧ v.counts = []
  releases : ∀ j v, j ∈ B.who (.release v) ↔ v ∈ s.desk.book.called j ∧ v.counts ≠ []
  last : ∀ j n, (∀ v ∈ B.last j n, v ∈ s.desk.book.called j ∧ v.list.coin = n) ∧ ∀ o ∈ s.desk.book.lists j n, B.last j n = some o.view
  jobs : ∀ l, (B.jobs l = none ↔ B.who l = ∅) ∧ ∀ y ∈ B.jobs l, match l with
    | .commit a => y = (s.commitJob (s.noise a) a, [])
    | .list l => y = (s.listJob key l, [])
    | .number v | .release v => y.1 = s.listJob key v.list ∧ ∀ t, v.toss = some t → Picked g key s.desk.shifts v.list t y.2
  bases : ∀ l, (B.bases l = none ↔ B.who (.list l) = ∅) ∧ ∀ J ∈ B.bases l, J = s.listJob key l
  /-- An honest keeper has released only after its test. -/
  cleared : ∀ j v, j ∈ B.who (.release v) → j ∈ keepers v.list.signers → v.counts.length = 1 → (j, v) ∈ B.cleared
def Inv (s : State R) (B : Rec R) : Prop := Kept g C C' key s ∧ Follows g key s B

/-- All honest signers have sent under the label of a valid list. -/
def Done (B : Rec R) (l : Label p) : Prop := l.signers \ C ⊆ B.who l ∧ B.who l ≠ ∅
/-- An earlier position has passed. -/
def Dead (B : Rec R) (l : Listing p) (i : ℕ) : Prop := ∃ k < i, (l, k) ∈ B.passed
/-- The sums of position i have shown on the view v. -/
def Shown (B : Rec R) (v : View p) (i : ℕ) : Prop := Done C B (.release v) ∧ Released v i ∧ ∃ y ∈ B.jobs (.release v), B.Live y.1 y.2 v i
/-- What holds beside on strict replies. -/
structure Tight (s : State R) (B : Rec R) : Prop where
  loc : Loc C (Dead B) s.desk.book
  opened : ∀ v, v ∈ B.opened ↔ Done C B (.number v) ∧ v.toss = some (s.vault.coins v.list.coin)
  cleared : ∀ j v, (j, v) ∈ B.cleared → numbered v ∈ B.opened ∧ ∃ y ∈ B.jobs (.number (numbered v)), v.numbers = y.1.numbers y.2
  covers : ∀ κ ∈ B.covers, ∃ v ∈ B.opened, ∃ x ∈ v.list.positions, x.kit = κ
  blinds : ∀ a ∈ B.blinds, (∃ v, Done C B (.number v) ∧ v ∉ B.opened ∧ a = (position v 0).attempt) ∨ ∃ v i, Shown C B v i ∧ a = (position v i).attempt
  passed : ∀ l i, (l, i) ∈ B.passed ↔ ∃ v, v.list = l ∧ Shown C B v i ∧ (s.listJob key l).Passes v i

/-- Each move keeps the invariant, and each of its posts is allowed. -/
def PartAlways : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) g key, Fine (R := R) C C' →
  Inv g C C' key ({} : State R) {} ∧ ∀ x (s : State R) B, Inv g C C' key s B → Always C (outerHost g C C' Q ν key x s) B fun r B' => Inv g C C' key r.2 B'
/-- On strict replies each post is fresh too. -/
def PartStrictly : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) g key, Fine (R := R) C C' →
  Tight C key ({} : State R) {} ∧ ∀ x (s : State R) B, Inv g C C' key s B → Tight C key s B →
    Strictly C (outerHost g C C' Q ν key x s) B fun r B' => Inv g C C' key r.2 B' ∧ Tight C key r.2 B'

end LargeTables.Wire.Ends
