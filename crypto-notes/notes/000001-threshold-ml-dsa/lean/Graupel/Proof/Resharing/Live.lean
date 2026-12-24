import Graupel.Proof.Resharing.BookTurn
import Graupel.Proof.Resharing.OutCoins
/-! # Graupel across resharing: live runs and shares -/
noncomputable section
namespace Graupel.Reshare.Runs
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Out (hashed drawn Hid)
open Graupel.Reshare.Out (Box Cells spot cell served after starting judged)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment)

/-! ## The ideal game, where runs and shares that are not live have cells of their own -/
def sorting (f : Flags L) : Box L kem.CT (Cells L kem.CT) (Out.Lasting L kem) := fun x t =>
  (fun y => (y.1, t.1, y.2)) <$> vault F C 6 true (means t.1 (steered f x.1 spot)) x t.2
def sortedHost : (x : Move (scheme F)) → Players F × Out.Lasting L kem × Flags L →
    Prog _ (Cells L kem.CT) (x.Reply × Players F × Out.Lasting L kem × Flags L)
  | .oracle z, w => (·, w) <$> cell z
  | .step i r x, w => if Allowed F w.1.log i r x then
      (fun y => (some (y.1.1, notes w.1.log.pub.1.pk y.1.1), after F w.1 i r x y.1 y.2.1, y.2.2,
        w.2.2.after C (w.1.core i) r x y.1)) <$>
        ((w.1.core i).step r x).serve (Out.served F cell (sorting F C w.2.2) i) (w.1.trace, w.2.1)
    else pure (none, w)
  | .corrupt _, w => pure (none, w)
  | .ideal _ x, _ => x.elim
def sorted : Game (Given F) (Moves F) (Forgery (types L kem.EK)) := .on Cells.law
  ((fun y => (y.1, y.2.1, y.2.2, ⟨[], [], []⟩)) <$> Out.opening F C cell (starting C 6)) (sortedHost F C)
  fun a w => judged F (strictly F moment (Both F)) (a, w.1, w.2.1)
/-- Cells of their own change nothing, since a run or a share keeps its status. -/
def Sorted : Prop := Always fun _ _ _ F C moment A => (ideal F C moment).chance A ≤ (sorted F C moment).chance A

/-! ## What holds of the flags -/
variable (f : Flags L) (P : Past L) (core : Seat L → Core E L) (l : Trace E L) (v : Vault L kem.CT)
structure Alive : Prop where
  olds : ∀ x q j, (x, q, j) ∈ f.olds → (q.old, j) ∉ C ∧ f.Holds (q.old, j) ∧ (core (q.old, j)).held.isSome ∧
    ∃ r, P.nonce (q.old, j) r = some x
  greeted : ∀ s r o tid x, (core s).runs r = .greeted o tid x → o.me.val < 128 → f.Holds s → (x, o.q, s.2) ∈ f.olds
  dealer : ∀ s r o d, P.joined s r = some (o, d) → o.me.val < 128 →
    Owns core s o ∧ (f.Holds s → ∃ x, P.nonce s r = some x ∧ (x, o.q, s.2) ∈ f.olds)
  lives : ∀ s r o d y, P.joined s r = some (o, d) → Ran F l o.q d y → (d ∈ f.lives ↔ f.Admits C o.q y)
  listed : ∀ d ∈ f.lives, ∃ s r o, P.joined s r = some (o, d)
  holders : ∀ s, s ∈ f.holders ↔ s ∉ C ∧ s.1 ≠ 0 ∧ (core s).held.isSome ∧ (v.ring s).rid ∈ f.lives
/-- Shares and runs keep their status. -/
structure Steady (f' : Flags L) : Prop where
  holds : ∀ s, (core s).held.isSome → (f'.Holds s ↔ f.Holds s)
  lives : ∀ s r o d, P.joined s r = some (o, d) → (d ∈ f'.lives ↔ d ∈ f.lives)
  olds : f.olds ⊆ f'.olds
/-- Each step of an honest machine keeps what holds of the flags. -/
def Living : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) f P core
  (a : Now E L kem.CT) table (Begun Begun' : Seat L → ℕ → Prop) s r (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT),
  Book F C P core a.trace a.vault table Begun → Alive F C f P core a.trace a.vault → s ∉ C →
  (∀ h new aux, x = .inl (.reshare h new aux) → ¬ Begun s r) →
  Paths F C s ((core s).step r x) a fun y b => Both F b.trace → ∀ P',
    Book F C P' (update core s y.2) b.trace b.vault table Begun' → After P core a.vault P' (update core s y.2) b.vault →
    Near s r P P' → (y.2.runs r = (core s).runs r ∨ y.2.runs r = .idle → P' = P) →
    Alive F C (f.after C (core s) r x y) P' (update core s y.2) b.trace b.vault ∧ Steady f P core (f.after C (core s) r x y)
end Graupel.Reshare.Runs
