import RimeCapped.Statement.Game
/-! # Both ways of keeping counts meet the premise

The game tests the true books of a party. A real party tests books of its own, in processes that run one after another. This file models such
processes, on disk and by a clock, and claims that each step that their tests pass is a step that the true books allow. -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Common Row Relation
variable {ρ : Row}

/-- The charges of a list of answered pairs in the direction v, in each part. -/
def charge1 (l : List (Places ρ.m × Challenge)) (v : Vec 5 ℝ) : ℝ := (l.map fun x => ρ.υ1 ^ 2 * energy (scale x.2 v) / ρ.V1).sum
def charge2 (l : List (Places ρ.m × Challenge)) (v : Vec 6 ℝ) : ℝ :=
  (l.map fun x => ρ.υ2 ^ 2 * ∑ p, scale x.2 v p ^ 2 / var x.1 p).sum
/-- The steps that the true books allow: Open, a response on a challenge under the peak, and the closing of slots. -/
inductive Books.Step : Books ρ → Books ρ → Prop
  | «open» (b) : b.att + ρ.K ≤ ρ.Qa → b.Holds ρ.ns → Step b ((b.opened ρ.ns).drawn ρ.K)
  | answer (b ℓ I c) : b.MayAnswer ℓ → Peak ρ.P c → Step b (b.answered ℓ I c)
  | close (b s) : Step b (b.closed s)
/-- The premise on counts. -/
def Books.Within (b : Books ρ) : Prop := b.att ≤ ρ.Qa ∧ b.res ≤ ρ.Q ∧ b.Holds 0

namespace Counts
/-- A clock counts span ticks from the start date, at time 0, to the end date. -/
inductive Way | disk | clock (span : ℕ)
/-- The amount that stands for a count with this bound, and the share of the budgets, after some ticks have accrued. -/
def Way.amount : Way → (ticks bound : ℕ) → ℕ | disk, _, n => n | clock span, t, n => n * t / span
def Way.share : Way → (ticks : ℕ) → ℝ | disk, _ => 1 | clock span, t => t / span
/-- The books of a process: its counts, its open slots, the pairs that it has charged, and its sums U. -/
structure Own (ρ : Row) where
  (att res : ℕ) (slots : Finset ℕ) (pairs : List (Places ρ.m × Challenge)) (U1 : Vec 5 ℝ → ℝ) (U2 : Vec 6 ℝ → ℝ)
def Own.zero : Own ρ := ⟨0, 0, ∅, [], 0, 0⟩
/-- The sums bound the charges of the pairs from above. -/
def Own.Bounds (o : Own ρ) : Prop := (∀ v, charge1 o.pairs v ≤ o.U1 v) ∧ ∀ v, charge2 o.pairs v ≤ o.U2 v
/-- The ledger's test for n_s more slots, with reserves p that are rounded up and budgets π that are rounded down from the share s. -/
def Own.Room (o : Own ρ) (s : ℝ) : Prop := ∃ p1 p2 π1 π2, Books.reserve1 ρ ≤ p1 ∧ Books.reserve2 ρ ≤ p2 ∧ π1 ≤ s * ρ.pool1 ∧ π2 ≤ s * ρ.pool2 ∧
  (∀ v, o.U1 v + (#o.slots + ρ.ns) * p1 * energy v ≤ π1 * energy v) ∧ ∀ v, o.U2 v + (#o.slots + ρ.ns) * p2 * energy v ≤ π2 * energy v
/-- What a load finds on disk. It holds all that the last process sent replies for, and perhaps a write whose reply never left. No slot is open. -/
def Own.Loads (o o' : Own ρ) : Prop := o.att ≤ o'.att ∧ o.res ≤ o'.res ∧ o.pairs <:+ o'.pairs ∧ o'.slots = ∅ ∧ o'.Bounds
/-- The true books, the books of the running process (none if it found no counts), the true time, the time of its recovery, and the ticks that it
has accrued. -/
structure World (ρ : Row) where (books : Books ρ) (own : Option (Own ρ)) (now since ticks : ℕ)
def World.start : World ρ := ⟨.empty, some .zero, 0, 0, 0⟩

inductive Step : Way → World ρ → World ρ → Prop
  | wait (way w) : Step way w { w with now := w.now + 1 }
  /-- The process reads the time since its recovery on a clock that does not run fast, and the date on a clock that is never behind. -/
  | read (span w elapsed late) : w.since + elapsed ≤ w.now → w.now ≤ late → late ≤ span →
      Step (.clock span) w { w with ticks := max w.ticks (min elapsed late) }
  | «open» (way w o) : w.own = some o → o.att + ρ.K ≤ way.amount w.ticks ρ.Qa → o.Room (way.share w.ticks) →
      Step way w { w with books := (w.books.opened ρ.ns).drawn ρ.K
                          own := some { o with att := o.att + ρ.K, slots := o.slots ∪ Ico w.books.next (w.books.next + ρ.ns) } }
  | answer (way w o ℓ I c U1 U2) : w.own = some o → o.res < way.amount w.ticks ρ.Q → ℓ ∈ o.slots → Peak ρ.P c →
      Own.Bounds ⟨o.att, o.res + 1, o.slots.erase ℓ, (I, c) :: o.pairs, U1, U2⟩ →
      Step way w { w with books := w.books.answered ℓ I c, own := some ⟨o.att, o.res + 1, o.slots.erase ℓ, (I, c) :: o.pairs, U1, U2⟩ }
  | close (way w o s) : w.own = some o → Step way w { w with books := w.books.closed s, own := some { o with slots := o.slots \ s } }
  /-- A reset takes other sums that still bound the charges. -/
  | reset (way w o U1 U2) : w.own = some o → Own.Bounds { o with U1 := U1, U2 := U2 } →
      Step way w { w with own := some { o with U1 := U1, U2 := U2 } }
  /-- A new process starts after the old one has ended, so all sessions are lost. It loads the counts, finds none, or starts at zero by a clock. -/
  | load (w o o') : w.own = some o → o.Loads o' → Step .disk w { w with books := w.books.closed w.books.slots, own := some o' }
  | lose (w) : Step .disk w { w with books := w.books.closed w.books.slots, own := none }
  | recover (span w) : Step (.clock span) w ⟨w.books.closed w.books.slots, some .zero, w.now, w.now, 0⟩
end Counts

/-- The values of a row that the counts need. Fit gives them. -/
def Row.Ledgered (ρ : Row) : Prop :=
  0 < ρ.V1 ∧ 0 < ρ.VB ∧ ρ.VB ≤ ρ.VA ∧ 0 ≤ ρ.η ∧ ρ.η ≤ 1 ∧ (ρ.η = 0 → ρ.υ1 = 0 ∧ ρ.υ2 = 0) ∧ 0 ≤ ρ.P ∧ 0 ≤ ρ.pool1 ∧ 0 ≤ ρ.pool2
/-- **The true books keep the premise,** and the game moves them by their steps alone, against any caller and on any answers of the oracles. -/
def BooksKeep : Prop := ∀ ρ : Row, ρ.Ledgered → (∀ b : Books ρ, ReflTransGen Books.Step .empty b → b.Within) ∧
  ((∀ I c, ρ.admits I c → Peak ρ.P c) → ∀ (D : Draws ρ) i a x (p : Prog (Move ρ) (Move.Reply D) Forgery),
    Leaves (fun r => ReflTransGen Books.Step .empty r.2.books) (p.serve (answer D i a x) ⟨none, none, [], .empty, [], []⟩))
/-- **Both ways pass only steps that the true books allow.** -/
def WaysKeep : Prop := ∀ ρ : Row, ρ.Ledgered → ∀ way (w w' : Counts.World ρ), ReflTransGen (Counts.Step way) .start w → Counts.Step way w w' →
  w'.books = w.books ∨ Books.Step w.books w'.books
end RimeCapped
